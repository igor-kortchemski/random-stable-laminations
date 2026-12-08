module

public import StableLaminations.Defs
public import BGW.Laminations.StableDimensionAuxCover
public import BGW.Laminations.StableDimensionAuxFaces

/-!
# Chords contained in a coded lamination, and coded endpoints

Deterministic lemmas shared by the proofs of Theorem 5.1 (dimension of `A`) and of the
identification of the coded endpoint sets at `θ = 2`.

* A nondegenerate chord contained in the coded set of a closed noncrossing relation whose coded set
  has empty interior is itself a coded chord. This is the compatibility argument of the library's
  dimension route (`StableLaminationDimension.compatible_of_contained_chord`), followed by
  `StableLaminationDimension.compatibleChord_eq_of_mem`. Consequently, for such a relation, the
  coded endpoint set `codedEndpoints` is the set of endpoints of the nondegenerate chords
  contained in the coded compact (`codedEndpoints_eq_image`).
* On a continuous excursion with distinct interior local minima, the endpoint sets coded by first
  returns and by the minimum relation of Definition 2.4 agree (`codedEndpoints_cadlag_eq_minimality`):
  a minimum pair which is not a first-return pair has a unique interior minimum time, which splits it
  into two first-return pairs.
-/

public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open StableLaminationDimension
open scoped ENNReal

namespace StableLaminations.Proofs.ChordLemma

/-! ## Private geometric prerequisites -/

-- Copied from random-trees-lean, BGW/Laminations/StableDimensionAuxCover.lean (private there).
/-- A disk subset of Hausdorff dimension below two has empty relative interior. -/
private theorem interior_eq_empty_of_dimH_lt_two' {S : Set ClosedDisk} (hS : dimH S < 2) :
    interior S = ∅ := by
  let B : Set ClosedDisk := (Subtype.val : ClosedDisk → ℂ) ⁻¹' Metric.ball 0 1
  have hdense : Dense B := by
    intro z
    rw [closure_subtype]
    have hB : (Subtype.val : ClosedDisk → ℂ) '' B = Metric.ball 0 1 := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.mpr Metric.ball_subset_closedBall
    rw [hB, closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact z.2
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨w, hwB, hwS⟩ := hdense.exists_mem_open isOpen_interior ⟨z, hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hwS)
  have hw : (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hwB
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
  have hsub : Metric.ball (w : ℂ) (min ε δ) ⊆ (Subtype.val : ClosedDisk → ℂ) '' S := by
    intro y hy
    rw [Metric.mem_ball, lt_min_iff] at hy
    have hnorm : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
      (hδB (Metric.mem_ball.mpr hy.2))
    exact ⟨⟨y, hnorm⟩, hball (Metric.mem_ball.mpr hy.1), rfl⟩
  have hle := dimH_mono hsub
  rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hε hδ)),
    Complex.finrank_real_complex, isometry_subtype_coe.dimH_image] at hle
  exact hS.not_ge (by simpa using hle)

-- Copied from random-trees-lean, BGW/Laminations/StableDimensionAuxCompatibility.lean (private there).
private theorem signed_eq_abs_of_mul_nonneg' {x y : ℝ} (hx : x ≠ 0) (h : 0 ≤ x * y) :
    (if 0 ≤ x then 1 else -1) * y = |y| := by
  by_cases hp : 0 ≤ x
  · have hpos : 0 < x := lt_of_le_of_ne hp hx.symm
    have hy : 0 ≤ y := nonneg_of_mul_nonneg_right h hpos
    simp [hp, abs_of_nonneg hy]
  · have hneg : x < 0 := lt_of_not_ge hp
    have hy : y ≤ 0 := by
      by_contra! hy
      exact (mul_neg_of_neg_of_pos hneg hy).not_ge h
    simp [hp, abs_of_nonpos hy]

private theorem compatible_of_contained_chord_of_diagonal' {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K) (hK : IsClosed K) (hnc : NonCrossingFamily K)
    (hempty : interior (codedSet K) = ∅)
    (p : unitInterval × unitInterval) (hp : chord p.1 p.2 ⊆ codedSet K) :
    ∀ q ∈ K, NonCrossingPair p q := by
  intro q hq
  by_cases hpne : boundaryPoint p.1 = boundaryPoint p.2
  · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq hpne _
  by_cases hqne : boundaryPoint q.1 = boundaryPoint q.2
  · exact (BrownianAux.nonCrossingPair_of_boundaryPoint_eq hqne _).symm
  by_contra hcross
  obtain ⟨z, hzp, hzq⟩ := Set.not_disjoint_iff.mp (fun h => hcross (Or.inr h))
  let B := Metric.sphere (0 : ℂ) 1
  let F (x : ℂ) := |chordSide p x| + |chordSide q x|
  have hF : Continuous F := (continuous_chordSide p).abs.add (continuous_chordSide q).abs
  have hB : B.Nonempty := ⟨1, by simp [B]⟩
  obtain ⟨x, hxB, hx⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hB hF.continuousOn
  have hpos : 0 < F x := by
    by_contra! hx0
    have hxp : chordSide p x = 0 := abs_eq_zero.mp
      (le_antisymm (by dsimp [F] at hx0; linarith [abs_nonneg (chordSide q x)]) (abs_nonneg _))
    have hxq : chordSide q x = 0 := abs_eq_zero.mp
      (le_antisymm (by dsimp [F] at hx0; linarith [abs_nonneg (chordSide p x)]) (abs_nonneg _))
    let w : ClosedDisk := ⟨x, Metric.sphere_subset_closedBall hxB⟩
    have hwp := (chordSide_eq_zero_iff hpne w).mp hxp
    have hnorm : ‖x‖ = 1 := by simpa [B, Metric.mem_sphere, dist_zero_right] using hxB
    have he := BrownianAux.endpoint_mem_segment_of_norm_one
      (BrownianAux.norm_boundaryPoint p.1) (BrownianAux.norm_boundaryPoint p.2) hnorm hwp
    apply hcross ((nonCrossingPair_iff_chordSide hqne).2 ?_)
    rcases he with he | he
    · rw [← he, hxq, zero_mul]
    · rw [← he, hxq, mul_zero]
  let V : Set ClosedDisk := {w | F w < F x}
  have hV : IsOpen V := isOpen_lt (hF.comp continuous_subtype_val) continuous_const
  have hzV : z ∈ V := by
    dsimp [V, F]
    rw [(chordSide_eq_zero_iff hpne _).2 (openSegment_subset_segment ℝ _ _ hzp),
      (chordSide_eq_zero_iff hqne _).2 (openSegment_subset_segment ℝ _ _ hzq)]
    simpa using hpos
  obtain ⟨w, hw, hwV⟩ :=
    (interior_eq_empty_iff_dense_compl.mp hempty).exists_mem_open hV ⟨z, hzV⟩
  have hqsub : chord q.1 q.2 ⊆ codedSet K :=
    fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨q, hq, hz⟩)
  have hpw : chordSide p w ≠ 0 := fun he => hw (hp ((chordSide_eq_zero_iff hpne _).mp he))
  have hqw : chordSide q w ≠ 0 := fun he => hw (hqsub ((chordSide_eq_zero_iff hqne _).mp he))
  let σ : ℝ := if 0 ≤ chordSide p w then 1 else -1
  let τ : ℝ := if 0 ≤ chordSide q w then 1 else -1
  let G (y : ℂ) := σ * chordSide p y + τ * chordSide q y
  let S : Set ℂ := {y | F x ≤ G y}
  have hG : Continuous G :=
    (continuous_const.mul (continuous_chordSide p)).add
      (continuous_const.mul (continuous_chordSide q))
  have hS : Convex ℝ S := by
    apply convex_iff_segment_subset.mpr
    intro y hy v hv a ha
    rw [segment_eq_image_lineMap] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    change F x ≤ G y at hy
    change F x ≤ G v at hv
    have h : G (AffineMap.lineMap y v t) = (1 - t) * G y + t * G v := by
      dsimp [G]
      rw [chordSide_lineMap, chordSide_lineMap]
      ring
    change F x ≤ G (AffineMap.lineMap y v t)
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hv ht.1]
  let U := closure (connectedComponentIn (codedSet K)ᶜ w)
  let C := (Subtype.val : ClosedDisk → ℂ) '' U
  have hGF (v : ClosedDisk) (hv : v ∈ U) : G v = F v := by
    dsimp only [G, F, σ, τ]
    rw [signed_eq_abs_of_mul_nonneg' hpw
        (mul_chordSide_nonneg_of_mem_closure_component hw hv hp hpne),
      signed_eq_abs_of_mul_nonneg' hqw
        (mul_chordSide_nonneg_of_mem_closure_component hw hv hqsub hqne)]
  have hCS : C ∩ B ⊆ S := by
    rintro y ⟨⟨v, hv, rfl⟩, hy⟩
    change F x ≤ G v
    rw [hGF v hv]
    exact (isMinOn_iff.mp hx) _ hy
  have hwC : (w : ℂ) ∈ C := ⟨w, subset_closure (mem_connectedComponentIn hw), rfl⟩
  have hCc : C ⊆ S := by
    have hHull : closure (convexHull ℝ (C ∩ B)) = C :=
      geomComponent_closure_eq_convexHull hdiag (isCompact_codedSet_of_isClosed hK).isClosed hnc hw
    exact hHull.symm.le.trans
      (closure_minimal (convexHull_min hCS hS) (isClosed_le continuous_const hG))
  have hle : F x ≤ G w := hCc hwC
  rw [hGF w (subset_closure (mem_connectedComponentIn hw))] at hle
  exact (show F w < F x from hwV).not_ge hle

/-- A whole chord contained in a closed coded set of empty interior is compatible with each
coded chord. Near a crossing, a complementary component cannot reach its circle points while
staying in both chord half-planes. Adding the circle allows the argument for any closed relation. -/
private theorem compatible_of_contained_chord' {K : Set (unitInterval × unitInterval)}
    (hK : IsClosed K) (hnc : NonCrossingFamily K) (hempty : interior (codedSet K) = ∅)
    (p : unitInterval × unitInterval) (hp : chord p.1 p.2 ⊆ codedSet K) :
    ∀ q ∈ K, NonCrossingPair p q := by
  let R := K ∪ diagonal unitInterval
  have hdiag (t : unitInterval) : (t, t) ∈ R := Or.inr rfl
  have hR : IsClosed R := hK.union isClosed_diagonal
  have hNC : NonCrossingFamily R := by
    intro s hs t ht
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact hnc s hs t ht
      · exact (BrownianAux.nonCrossingPair_of_boundaryPoint_eq
          (congrArg boundaryPoint (show t.1 = t.2 from ht)) s).symm
    · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq
        (congrArg boundaryPoint (show s.1 = s.2 from hs)) t
  have heq : codedSet R = codedSet K ∪ range boundaryPoint := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hz⟩ := (mem_codedSet_iff hdiag).mp hz
      rcases hs with hs | hs
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, hs, hz⟩))
      · right
        change (z : ℂ) ∈ segment ℝ (boundaryPoint s.1 : ℂ) (boundaryPoint s.2 : ℂ) at hz
        rw [← show s.1 = s.2 from hs, segment_same, mem_singleton_iff] at hz
        exact ⟨s.1, Subtype.ext hz.symm⟩
    · rintro (hz | hz)
      · rcases hz with hz | hz
        · exact Or.inl hz
        · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.mp hz
          exact (mem_codedSet_iff hdiag).mpr ⟨s, Or.inl hs, hz⟩
      · obtain ⟨s, rfl⟩ := hz
        exact (mem_codedSet_iff hdiag).mpr ⟨(s, s), hdiag s, left_mem_segment ℝ _ _⟩
  have hcircle : interior (range boundaryPoint) = ∅ := by
    apply interior_eq_empty_of_dimH_lt_two'
    rw [← image_univ, dimH_boundaryPoint_image, ← isometry_subtype_coe.dimH_image]
    exact (dimH_mono (subset_univ _)).trans_lt (by rw [Real.dimH_univ]; norm_num)
  have hemptyR : interior (codedSet R) = ∅ := by
    rw [heq, interior_union_isClosed_of_interior_empty
      (isCompact_codedSet_of_isClosed hK).isClosed hcircle, hempty]
  intro q hq
  apply compatible_of_contained_chord_of_diagonal' hdiag hR hNC hemptyR p ?_ q (Or.inl hq)
  rw [heq]
  exact hp.trans subset_union_left

/-! ## Chords contained in a coded set -/

/-- A nondegenerate chord contained in the coded set of a closed noncrossing relation containing
the diagonal, whose coded set has empty interior, is a coded chord. -/
theorem exists_chord_eq_of_chord_subset {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K) (hK : IsClosed K) (hnc : NonCrossingFamily K)
    (hempty : interior (codedSet K) = ∅) {u v : unitInterval}
    (huv : boundaryPoint u ≠ boundaryPoint v) (hsub : chord u v ⊆ codedSet K) :
    ∃ q ∈ K, chord u v = chord q.1 q.2 := by
  have hcompat :=
    compatible_of_contained_chord' hK hnc hempty (u, v) hsub
  obtain ⟨w, hw⟩ := StableLaminationDimension.exists_mem_openChord u v
  exact StableLaminationDimension.compatibleChord_eq_of_mem hdiag (p := (u, v)) huv hcompat hw
    (hsub (openSegment_subset_segment ℝ _ _ hw))

/-- Under the hypotheses of `exists_chord_eq_of_chord_subset`, for a symmetric relation, an
endpoint of a nondegenerate chord contained in the coded set is a coded endpoint. -/
theorem mem_codedEndpoints_of_chord_subset {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K)
    (hsymm : ∀ s t : unitInterval, (s, t) ∈ K → (t, s) ∈ K)
    (hK : IsClosed K) (hnc : NonCrossingFamily K) (hempty : interior (codedSet K) = ∅)
    {u v : unitInterval} (huv : boundaryPoint u ≠ boundaryPoint v)
    (hsub : chord u v ⊆ codedSet K) :
    ((boundaryPoint u : ClosedDisk) : ℂ) ∈ codedEndpoints K := by
  obtain ⟨q, hq, he⟩ := exists_chord_eq_of_chord_subset hdiag hK hnc hempty huv hsub
  have hu : boundaryPoint u ∈ chord q.1 q.2 := by
    rw [← he]
    exact left_mem_segment ℝ _ _
  have hv : boundaryPoint v ∈ chord q.1 q.2 := by
    rw [← he]
    exact right_mem_segment ℝ _ _
  have h₁ := StableLaminationDimension.boundary_endpoints_of_mem_chord hu
  have h₂ := StableLaminationDimension.boundary_endpoints_of_mem_chord hv
  have hne : boundaryPoint q.1 ≠ boundaryPoint q.2 := by
    intro h
    rw [h] at h₁ h₂
    exact huv ((h₁.elim id id).trans (h₂.elim id id).symm)
  rcases h₁ with h | h
  · exact ⟨q.1, q.2, hq, hne, congrArg Subtype.val h⟩
  · exact ⟨q.2, q.1, hsymm q.1 q.2 hq, hne.symm, congrArg Subtype.val h⟩

/-- Coded endpoints are monotone in the relation. -/
theorem codedEndpoints_mono {K K' : Set (unitInterval × unitInterval)} (h : K ⊆ K') :
    codedEndpoints K ⊆ codedEndpoints K' := by
  rintro x ⟨s, t, hst, hne, rfl⟩
  exact ⟨s, t, h hst, hne, rfl⟩

/-- A coded endpoint is an endpoint of a nondegenerate chord of the coded compact. -/
theorem codedEndpoints_subset_image (K : Set (unitInterval × unitInterval)) :
    codedEndpoints K ⊆
      Subtype.val '' (boundaryPoint '' laminationEndpointTimes (codedCompactsOfRelation K)) := by
  rintro x ⟨s, t, hst, hne, rfl⟩
  refine ⟨boundaryPoint s, ⟨s, ⟨t, hne, fun z hz => ?_⟩, rfl⟩, rfl⟩
  exact subset_closure (Or.inr (mem_iUnion₂.mpr ⟨(s, t), hst, hz⟩))

/-- The coded endpoints of `K` are the endpoints of the nondegenerate chords contained in the
compact coded by `K`, as soon as this compact is the raw coded set of a closed noncrossing
symmetric relation `K'` containing the diagonal, of dimension below two, whose coded endpoints are
coded endpoints of `K`. -/
theorem codedEndpoints_eq_image {K K' : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K')
    (hsymm : ∀ s t : unitInterval, (s, t) ∈ K' → (t, s) ∈ K')
    (hK : IsClosed K') (hnc : NonCrossingFamily K')
    (hcoe : (codedCompactsOfRelation K : Set ClosedDisk) = codedSet K')
    (hdim : dimH (codedCompactsOfRelation K : Set ClosedDisk) < 2)
    (hsub : codedEndpoints K' ⊆ codedEndpoints K) :
    codedEndpoints K =
      Subtype.val '' (boundaryPoint '' laminationEndpointTimes (codedCompactsOfRelation K)) := by
  have hempty : interior (codedSet K') = ∅ := by
    rw [← hcoe]
    exact interior_eq_empty_of_dimH_lt_two' hdim
  refine Set.Subset.antisymm (codedEndpoints_subset_image K) ?_
  rintro _ ⟨_, ⟨u, ⟨v, huv, hchord⟩, rfl⟩, rfl⟩
  refine hsub (mem_codedEndpoints_of_chord_subset hdiag hsymm hK hnc hempty huv ?_)
  rw [← hcoe]
  exact hchord

/-! ## First returns and minimum pairs on a continuous path -/

/-- On a continuous path, `(s, t)` is a first-return pair iff `s < t`, the path takes the same
value at `s` and `t`, and stays strictly above it in between. -/
theorem isFirstReturn_iff_of_continuous {Z : D 1 ℝ} {f : C(unitInterval, ℝ)}
    (hf : ∀ t, Z t = f t) {s t : unitInterval} :
    IsFirstReturn Z s t ↔ s < t ∧ f t = f s ∧ ∀ r ∈ Ioo s t, f s < f r := by
  have hZ : (Z : unitInterval → ℝ) = f := funext hf
  have hl (t : unitInterval) : Function.leftLim Z t = f t := by
    rw [hZ]
    exact f.continuous.continuousWithinAt.leftLim_eq
  rw [isFirstReturn_iff Z (fun t => (hl t).trans_le (hf t).ge)]
  simp only [hl, hf]

/-- On a continuous path, first-return pairs (and the diagonal) are minimum pairs in the sense of
Definition 2.4. -/
theorem cadlagChordRelation_subset_minimality {Z : D 1 ℝ} {f : C(unitInterval, ℝ)}
    (hf : ∀ t, Z t = f t) : cadlagChordRelation Z ⊆ minimalityChordRelation Z := by
  have key : ∀ {s t : unitInterval}, IsFirstReturn Z s t →
      s < t ∧ f s = f t ∧ ∀ r : unitInterval, s ≤ r → r ≤ t → f s ≤ f r := by
    intro s t h
    obtain ⟨hst, he, hgt⟩ := (isFirstReturn_iff_of_continuous hf).1 h
    refine ⟨hst, he.symm, fun r h1 h2 => ?_⟩
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1]
    rcases h2.eq_or_lt with h2 | h2
    · rw [h2]
      exact he.ge
    exact (hgt r ⟨h1, h2⟩).le
  rintro ⟨a, b⟩ (h | h | h)
  · change a = b at h
    subst h
    show Z a = Z a ∧ ∀ r : unitInterval, min a a ≤ r → r ≤ max a a → Z a ≤ Z r
    refine ⟨rfl, fun r h1 h2 => ?_⟩
    rw [min_self] at h1
    rw [max_self] at h2
    exact le_of_eq (by rw [le_antisymm h2 h1])
  · change IsFirstReturn Z a b at h
    obtain ⟨hst, he, hle⟩ := key h
    show Z a = Z b ∧ ∀ r : unitInterval, min a b ≤ r → r ≤ max a b → Z a ≤ Z r
    rw [min_eq_left hst.le, max_eq_right hst.le]
    simp only [hf]
    exact ⟨he, hle⟩
  · change IsFirstReturn Z b a at h
    obtain ⟨hst, he, hle⟩ := key h
    show Z a = Z b ∧ ∀ r : unitInterval, min a b ≤ r → r ≤ max a b → Z a ≤ Z r
    rw [min_eq_right hst.le, max_eq_left hst.le]
    simp only [hf]
    exact ⟨he.symm, fun r h1 h2 => he.symm.le.trans (hle r h1 h2)⟩

/-- On a path vanishing at times zero and one and positive in between, two distinct times with
the same value and distinct boundary images are interior times. -/
theorem interior_of_boundaryPoint_ne {f : C(unitInterval, ℝ)} (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hpos : ∀ t : unitInterval, 0 < t → t < 1 → 0 < f t) {s t : unitInterval} (hst : s < t)
    (he : f s = f t) (hne : boundaryPoint s ≠ boundaryPoint t) : 0 < s ∧ t < 1 := by
  have hs : 0 < s := by
    by_contra! h
    have hs0 : s = 0 := le_antisymm h bot_le
    subst hs0
    have ht1 : t = 1 := by
      by_contra ht1
      have ht1' : t < 1 := lt_of_le_of_ne le_top ht1
      rw [hf0] at he
      exact (hpos t hst ht1').ne' he.symm
    subst ht1
    exact hne boundaryPoint_zero_eq_one
  refine ⟨hs, ?_⟩
  by_contra! h
  have ht1 : t = 1 := le_antisymm le_top h
  subst ht1
  rw [hf1] at he
  exact (hpos s hs hst).ne' he

/-- On a continuous path with distinct interior local minima, a minimum pair `s < t` of interior
times is a first-return pair, or its unique interior minimum time `u` splits it into the two
first-return pairs `(s, u)` and `(u, t)`. -/
theorem firstReturn_split {f : C(unitInterval, ℝ)} (hdist : DistinctLocalMinima f)
    {s t : unitInterval} (hst : s < t) (hs : 0 < s) (ht : t < 1) (he : f s = f t)
    (hle : ∀ r ∈ Icc s t, f s ≤ f r) :
    (∃ u ∈ Ioo s t, (s < u ∧ f u = f s ∧ ∀ r ∈ Ioo s u, f s < f r) ∧
        (u < t ∧ f t = f u ∧ ∀ r ∈ Ioo u t, f u < f r)) ∨
      (s < t ∧ f t = f s ∧ ∀ r ∈ Ioo s t, f s < f r) := by
  by_cases h : ∃ u ∈ Ioo s t, f u = f s
  · obtain ⟨u, hu, hfu⟩ := h
    have hlocal : ∀ w ∈ Ioo s t, f w = f s → IsLocalMin f w := by
      intro w hw hfw
      refine Filter.eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun y hy => ?_
      exact (le_of_eq hfw).trans (hle y ⟨hy.1.le, hy.2.le⟩)
    have huniq : ∀ w ∈ Ioo s t, f w = f s → w = u := fun w hw hfw =>
      hdist ⟨hs.trans hw.1, hw.2.trans ht⟩ ⟨hs.trans hu.1, hu.2.trans ht⟩
        (hlocal w hw hfw) (hlocal u hu hfu) (hfw.trans hfu.symm)
    have hstrict : ∀ w ∈ Ioo s t, w ≠ u → f s < f w := fun w hw hwu =>
      lt_of_le_of_ne (hle w ⟨hw.1.le, hw.2.le⟩) fun h' => hwu (huniq w hw h'.symm)
    refine Or.inl ⟨u, hu, ⟨hu.1, hfu, fun r hr => hstrict r ⟨hr.1, hr.2.trans hu.2⟩ hr.2.ne⟩,
      ⟨hu.2, by rw [hfu, he], fun r hr => ?_⟩⟩
    rw [hfu]
    exact hstrict r ⟨hu.1.trans hr.1, hr.2⟩ hr.1.ne'
  · push Not at h
    exact Or.inr ⟨hst, he.symm, fun r hr =>
      lt_of_le_of_ne (hle r ⟨hr.1.le, hr.2.le⟩) fun h' => h r hr h'.symm⟩

/-- On a continuous excursion with distinct interior local minima, every endpoint of a
nondegenerate minimum pair is an endpoint of a nondegenerate first-return pair. -/
theorem exists_cadlag_partner {Z : D 1 ℝ} {f : C(unitInterval, ℝ)} (hf : ∀ t, Z t = f t)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hpos : ∀ t : unitInterval, 0 < t → t < 1 → 0 < f t)
    (hdist : DistinctLocalMinima f) {a b : unitInterval}
    (hab : (a, b) ∈ minimalityChordRelation Z) (hne : boundaryPoint a ≠ boundaryPoint b) :
    ∃ c, (a, c) ∈ cadlagChordRelation Z ∧ boundaryPoint a ≠ boundaryPoint c := by
  obtain ⟨he, hle⟩ : Z a = Z b ∧
      ∀ r : unitInterval, min a b ≤ r → r ≤ max a b → Z a ≤ Z r := hab
  simp only [hf] at he hle
  have hne' : a ≠ b := fun h => hne (congrArg boundaryPoint h)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hle
    obtain ⟨ha, hb⟩ := interior_of_boundaryPoint_ne hf0 hf1 hpos hlt he hne
    rcases firstReturn_split hdist hlt ha hb he (fun r hr => hle r hr.1 hr.2) with
      ⟨u, hu, h1, -⟩ | h1
    · refine ⟨u, Or.inr (Or.inl ((isFirstReturn_iff_of_continuous hf).2 h1)), fun h => ?_⟩
      exact hu.1.ne (StableLaminationDimension.boundaryPoint_interior_inj ⟨ha, hlt.trans hb⟩ h)
    · exact ⟨b, Or.inr (Or.inl ((isFirstReturn_iff_of_continuous hf).2 h1)), hne⟩
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hle
    obtain ⟨hb, ha⟩ := interior_of_boundaryPoint_ne hf0 hf1 hpos hlt he.symm hne.symm
    rcases firstReturn_split hdist hlt hb ha he.symm
        (fun r hr => (le_of_eq he.symm).trans (hle r hr.1 hr.2)) with
      ⟨u, hu, -, h2⟩ | h2
    · refine ⟨u, Or.inr (Or.inr ((isFirstReturn_iff_of_continuous hf).2 h2)), fun h => ?_⟩
      exact hu.2.ne' (StableLaminationDimension.boundaryPoint_interior_inj ⟨hb.trans hlt, ha⟩ h)
    · exact ⟨b, Or.inr (Or.inr ((isFirstReturn_iff_of_continuous hf).2 h2)), hne⟩

/-- On a continuous excursion with distinct interior local minima, the endpoint sets coded by
first returns and by the minimum relation of Definition 2.4 agree. -/
theorem codedEndpoints_cadlag_eq_minimality {Z : D 1 ℝ} {f : C(unitInterval, ℝ)}
    (hf : ∀ t, Z t = f t) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hpos : ∀ t : unitInterval, 0 < t → t < 1 → 0 < f t) (hdist : DistinctLocalMinima f) :
    codedEndpoints (cadlagChordRelation Z) = codedEndpoints (minimalityChordRelation Z) := by
  refine Set.Subset.antisymm (codedEndpoints_mono (cadlagChordRelation_subset_minimality hf)) ?_
  rintro x ⟨s, t, hst, hne, rfl⟩
  obtain ⟨c, hc, hne'⟩ := exists_cadlag_partner hf hf0 hf1 hpos hdist hst hne
  exact ⟨s, c, hc, hne', rfl⟩

/-- The continuous minimality relation of `f` is contained in the minimum relation of
Definition 2.4 of any path with the same values. -/
theorem continuousChordRelation_subset_minimality {Z : D 1 ℝ} {f : C(unitInterval, ℝ)}
    (hf : ∀ t, Z t = f t) : continuousChordRelation f ⊆ minimalityChordRelation Z := by
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  change f (min a b) = f (max a b) at h1
  change f (min a b) = BGW.ContinuumTrees.Coding.intervalMin f a b at h2
  show Z a = Z b ∧ ∀ r : unitInterval, min a b ≤ r → r ≤ max a b → Z a ≤ Z r
  simp only [hf]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at h1 ⊢
    rw [min_eq_left hab] at h2
    refine ⟨h1, fun r hr1 hr2 => ?_⟩
    rw [h2]
    exact BGW.ContinuumTrees.Coding.intervalMin_le f a b (by rw [uIcc_of_le hab]; exact ⟨hr1, hr2⟩)
  · rw [min_eq_right hab, max_eq_left hab] at h1 ⊢
    rw [min_eq_right hab] at h2
    refine ⟨h1.symm, fun r hr1 hr2 => ?_⟩
    rw [← h1, h2]
    exact BGW.ContinuumTrees.Coding.intervalMin_le f a b (by rw [uIcc_of_ge hab]; exact ⟨hr1, hr2⟩)

end StableLaminations.Proofs.ChordLemma

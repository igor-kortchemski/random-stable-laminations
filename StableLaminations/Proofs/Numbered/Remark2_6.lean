module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition2_5

/-!
# Proof of `StableLaminations.remark_2_6`

The geometric component theorem supplies at least three circle vertices.  Maximality makes every
chord joining two closure vertices compatible with the whole relation; hence two such chords are
compatible with each other.  Four distinct circle vertices would therefore contain crossing
alternating diagonals.  The closure is consequently the convex hull of exactly three vertices.
The half-plane description of a component identifies its interior with the original face.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark2_6

open StableLaminations.Proofs.Numbered.Definition2_2
open StableLaminations.Proofs.Numbered.Proposition2_5

private theorem planeComplement_eq_image' (K : NonemptyCompacts ClosedDisk) :
    Metric.closedBall (0 : ℂ) 1 \ toPlane K =
      Subtype.val '' ((K : Set ClosedDisk)ᶜ) := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    intro hz
    exact hx.2 ⟨⟨x, hx.1⟩, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.2, ?_⟩
    rintro ⟨w, hw, hzw⟩
    exact hz (Subtype.ext hzw ▸ hw)

private theorem image_connectedComponentIn_compl' (K : NonemptyCompacts ClosedDisk)
    (z : ClosedDisk) (hz : z ∈ ((K : Set ClosedDisk)ᶜ)) :
    Subtype.val '' connectedComponentIn ((K : Set ClosedDisk)ᶜ) z =
      connectedComponentIn (Metric.closedBall (0 : ℂ) 1 \ toPlane K) (z : ℂ) := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ toPlane K
  have hS : S = Subtype.val '' ((K : Set ClosedDisk)ᶜ) := planeComplement_eq_image' K
  have hpre : Subtype.val ⁻¹' S = ((K : Set ClosedDisk)ᶜ) := by
    rw [hS, Set.preimage_image_eq _ Subtype.val_injective]
  have hSrange : S ⊆ Set.range (Subtype.val : ClosedDisk → ℂ) := by
    rw [hS]
    exact Set.image_subset_range _ _
  let e : (Subtype.val ⁻¹' S) ≃ₜ S :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hSrange
  change Subtype.val '' connectedComponentIn ((K : Set ClosedDisk)ᶜ) z =
    connectedComponentIn S (z : ℂ)
  rw [← hpre]
  have he := e.image_connectedComponentIn (s := Set.univ)
    (x := ⟨z, hpre.symm ▸ hz⟩) (Set.mem_univ _)
  have hzS : (z : ℂ) ∈ S := by
    change z ∈ Subtype.val ⁻¹' S
    exact hpre.symm ▸ hz
  rw [connectedComponentIn_eq_image (hpre.symm ▸ hz),
    connectedComponentIn_eq_image hzS]
  simp only [connectedComponentIn_univ, Set.image_univ, e.surjective.range_eq] at he
  have he_base : e ⟨z, hpre.symm ▸ hz⟩ = (⟨(z : ℂ), hzS⟩ : S) := by
    apply Subtype.ext
    rfl
  rw [he_base] at he
  have he' := congrArg (Set.image (Subtype.val : S → ℂ)) he
  simpa [Set.image_image, e] using he'

/-- Copied from random-trees-lean, BGW/Laminations/StableDimensionAuxFaces.lean (private there). -/
private theorem diskComponent_interior' {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    {z w : ClosedDisk} (hw : w ∈ connectedComponentIn (codedSet R)ᶜ z) :
    (w : ℂ) ∈ interior ((Subtype.val : ClosedDisk → ℂ) ''
      closure (connectedComponentIn (codedSet R)ᶜ z)) := by
  let : LocallyPathConnectedSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have hU : IsOpen (connectedComponentIn (codedSet R)ᶜ z) :=
    hclosed.isOpen_compl.connectedComponentIn
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU w hw
  have hnormle : ‖(w : ℂ)‖ ≤ 1 := by
    have h := w.property
    change dist (w : ℂ) 0 ≤ 1 at h
    rwa [dist_zero_right] at h
  have hn : ‖(w : ℂ)‖ < 1 := lt_of_le_of_ne hnormle fun he => by
    obtain ⟨t, ht⟩ := exists_boundaryPoint_coe he
    have hw' : w = boundaryPoint t := Subtype.ext ht.symm
    subst w
    exact connectedComponentIn_subset _ _ hw
      (Or.inr (mem_iUnion.2 ⟨(t, t), mem_iUnion.2 ⟨hdiag t, left_mem_segment ℝ _ _⟩⟩))
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨min ε (1 - ‖(w : ℂ)‖), lt_min hε (sub_pos.mpr hn), ?_⟩)
  intro x hx
  have hdist : dist x (w : ℂ) < 1 - ‖(w : ℂ)‖ :=
    (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
  have hxD : x ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall]
    linarith [dist_triangle x (w : ℂ) 0, dist_zero_right (w : ℂ)]
  let v : ClosedDisk := ⟨x, hxD⟩
  have hv : v ∈ Metric.ball w ε := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
  exact ⟨v, subset_closure (hεU hv), rfl⟩

private theorem not_mem_codedSet_of_interior {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) {z w : ClosedDisk}
    (hz : z ∈ (codedSet R)ᶜ)
    (_hw : w ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hwi : (w : ℂ) ∈ interior ((Subtype.val : ClosedDisk → ℂ) ''
      closure (connectedComponentIn (codedSet R)ᶜ z))) :
    w ∈ (codedSet R)ᶜ := by
  intro hwR
  let K : Set ℂ := (Subtype.val : ClosedDisk → ℂ) ''
    closure (connectedComponentIn (codedSet R)ᶜ z)
  have hKdisk : K ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro x ⟨v, hv, rfl⟩
    exact v.property
  have hwnorm : ‖(w : ℂ)‖ < 1 := by
    have hi := interior_mono hKdisk hwi
    rw [interior_closedBall'] at hi
    simpa [Metric.mem_ball, dist_zero_right] using hi
  obtain ⟨p, hp, hwp⟩ := (StableLaminationDimension.mem_codedSet_iff hdiag).mp hwR
  have hpne : boundaryPoint p.1 ≠ boundaryPoint p.2 := by
    intro he
    change (w : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hwp
    rw [← he, segment_same, Set.mem_singleton_iff] at hwp
    rw [hwp, BrownianAux.norm_boundaryPoint] at hwnorm
    exact lt_irrefl 1 hwnorm
  have hzside : StableLaminationDimension.chordSide p z ≠ 0 := by
    intro he
    exact hz ((StableLaminationDimension.mem_codedSet_iff hdiag).mpr
      ⟨p, hp, (StableLaminationDimension.chordSide_eq_zero_iff hpne z).mp he⟩)
  have hwside : StableLaminationDimension.chordSide p w = 0 :=
    (StableLaminationDimension.chordSide_eq_zero_iff hpne w).mpr hwp
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.mp isOpen_interior (w : ℂ) hwi
  let D : ℝ := dist (z : ℂ) (w : ℂ)
  let δ : ℝ := ε / (2 * (D + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let t : ℝ := 1 + δ
  let x : ℂ := AffineMap.lineMap (z : ℂ) (w : ℂ) t
  have hdist : dist x (w : ℂ) < ε := by
    have hone : AffineMap.lineMap (z : ℂ) (w : ℂ) (1 : ℝ) = (w : ℂ) :=
      AffineMap.lineMap_apply_one _ _
    have hte : dist t 1 = δ := by
      rw [Real.dist_eq]
      dsimp [t]
      rw [show 1 + δ - 1 = δ by ring, abs_of_pos hδ]
    change dist (AffineMap.lineMap (z : ℂ) (w : ℂ) t) (w : ℂ) < ε
    calc
      dist (AffineMap.lineMap (z : ℂ) (w : ℂ) t) (w : ℂ) =
          dist (AffineMap.lineMap (z : ℂ) (w : ℂ) t)
            (AffineMap.lineMap (z : ℂ) (w : ℂ) (1 : ℝ)) := by rw [hone]
      _ = dist t 1 * dist (z : ℂ) (w : ℂ) := dist_lineMap_lineMap _ _ _ _
      _ = δ * dist (z : ℂ) (w : ℂ) := by rw [hte]
      _ ≤ δ * (D + 1) := by
        apply mul_le_mul_of_nonneg_left _ hδ.le
        dsimp [D]
        linarith
      _ = ε / 2 := by
        dsimp [δ]
        field_simp [show D + 1 ≠ 0 by dsimp [D]; positivity]
      _ < ε := half_lt_self hε
  have hxK : x ∈ K := interior_subset (hεK (Metric.mem_ball.mpr hdist))
  obtain ⟨v, hv, hvx⟩ := hxK
  have hsub : chord p.1 p.2 ⊆ codedSet R := fun y hy =>
    (StableLaminationDimension.mem_codedSet_iff hdiag).mpr ⟨p, hp, hy⟩
  have hside := StableLaminationDimension.mul_chordSide_nonneg_of_mem_closure_component
    hz hv hsub hpne
  have hvx' : (v : ℂ) = AffineMap.lineMap (z : ℂ) (w : ℂ) t := hvx
  rw [hvx', StableLaminationDimension.chordSide_lineMap, hwside] at hside
  have ht : 1 - t < 0 := by dsimp [t]; linarith
  nlinarith [mul_self_pos.mpr hzside]

private theorem image_interior_closure {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    {z : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ) :
    Subtype.val '' connectedComponentIn (codedSet R)ᶜ z =
      interior ((Subtype.val : ClosedDisk → ℂ) ''
        closure (connectedComponentIn (codedSet R)ᶜ z)) := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact diskComponent_interior' hdiag hclosed hw
  · intro hx
    obtain ⟨w, hw, rfl⟩ := interior_subset hx
    have hwR := not_mem_codedSet_of_interior hdiag hz hw hx
    exact ⟨w, StableLaminationDimension.mem_component_of_mem_closure hclosed hw hwR, rfl⟩


private theorem paperEnds_eq_of_paperLeaf_eq {p q : unitInterval × unitInterval}
    (h : paperLeaf p = paperLeaf q) : paperEnds p = paperEnds q := by
  have hone (r : unitInterval × unitInterval) {x : ℂ} (hx : x ∈ paperEnds r) : ‖x‖ = 1 := by
    rcases hx with hx | hx
    · rw [hx]
      exact BrownianAux.norm_boundaryPoint r.1
    · rw [Set.mem_singleton_iff.mp hx]
      exact BrownianAux.norm_boundaryPoint r.2
  ext x
  constructor
  · intro hx
    have hn := hone p hx
    have hx' : x ∈ paperLeaf q := by
      rw [← h]
      rcases hx with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    exact BrownianAux.endpoint_mem_segment_of_norm_one
      (BrownianAux.norm_boundaryPoint q.1) (BrownianAux.norm_boundaryPoint q.2) hn hx'
  · intro hx
    have hn := hone q hx
    have hx' : x ∈ paperLeaf p := by
      rw [h]
      rcases hx with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    exact BrownianAux.endpoint_mem_segment_of_norm_one
      (BrownianAux.norm_boundaryPoint p.1) (BrownianAux.norm_boundaryPoint p.2) hn hx'

private theorem span_lt_one {a d : unitInterval} (h : a < d)
    (hne : boundaryPoint a ≠ boundaryPoint d) : (d : ℝ) - a < 1 := by
  by_contra! hn
  have ha : a = 0 := by apply Subtype.ext; change (a : ℝ) = 0; linarith [a.2.1, d.2.2]
  have hd : d = 1 := by apply Subtype.ext; change (d : ℝ) = 1; linarith [a.2.1, d.2.2]
  subst a
  subst d
  exact hne boundaryPoint_zero_eq_one

private theorem no_fourth_vertex {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) {z : ClosedDisk}
    (hz : z ∈ (codedSet R)ᶜ) (hmax : IsMaximalPaperFamily R)
    {a b c d : unitInterval}
    (ha : boundaryPoint a ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hb : boundaryPoint b ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hc : boundaryPoint c ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hd : boundaryPoint d ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hab : boundaryPoint a ≠ boundaryPoint b) (hac : boundaryPoint a ≠ boundaryPoint c)
    (had : boundaryPoint a ≠ boundaryPoint d) (hbc : boundaryPoint b ≠ boundaryPoint c)
    (hbd : boundaryPoint b ≠ boundaryPoint d) (hcd : boundaryPoint c ≠ boundaryPoint d) :
    False := by
  let P : unitInterval → Prop := fun u =>
    boundaryPoint u ∈ closure (connectedComponentIn (codedSet R)ᶜ z)
  have related (u v : unitInterval) (hu : P u) (hv : P v) :
      ∃ q ∈ R, paperLeaf (u, v) = paperLeaf q := by
    apply hmax.2 (u, v)
    intro q hq
    apply (nonCrossingPair_iff_paperCompatible (u, v) q).mp
    exact StableLaminationDimension.closedComponent_pair_compatible hdiag hz hu hv q hq
  have compatible (u v r s : unitInterval) (hu : P u) (hv : P v) (hr : P r) (hs : P s) :
      paperCompatible (u, v) (r, s) := by
    obtain ⟨q₁, hq₁, he₁⟩ := related u v hu hv
    obtain ⟨q₂, hq₂, he₂⟩ := related r s hr hs
    have he₁' := paperEnds_eq_of_paperLeaf_eq he₁
    have he₂' := paperEnds_eq_of_paperLeaf_eq he₂
    have h := hmax.1 q₁ hq₁ q₂ hq₂
    unfold paperCompatible at h ⊢
    rwa [← he₁, ← he₂, ← he₁', ← he₂'] at h
  have crossing (w x y v : unitInterval) (hw : P w) (hx : P x) (hy : P y) (hv : P v)
      (hwv : boundaryPoint w ≠ boundaryPoint v) (hwx : w < x) (hxy : x < y) (hyv : y < v) :
      False := by
    have hnc := (nonCrossingPair_iff_paperCompatible (w, y) (x, v)).mpr
      (compatible w y x v hw hy hx hv)
    exact BrownianAux.not_nonCrossingPair_of_alternating hwx hxy hyv
      (span_lt_one (hwx.trans (hxy.trans hyv)) hwv) hnc
  have extend (w x y : unitInterval) (hw : P w) (hx : P x) (hy : P y)
      (hdw : boundaryPoint d ≠ boundaryPoint w) (hdx : boundaryPoint d ≠ boundaryPoint x)
      (hdy : boundaryPoint d ≠ boundaryPoint y) (hwy : boundaryPoint w ≠ boundaryPoint y)
      (hwx : w < x) (hxy : x < y) : False := by
    rcases lt_trichotomy d w with hdw' | heq | hwd
    · exact crossing d w x y hd hw hx hy hdy hdw' hwx hxy
    · subst d
      exact hdw rfl
    · rcases lt_trichotomy d x with hdx' | heq | hxd
      · exact crossing w d x y hw hd hx hy hwy hwd hdx' hxy
      · subst d
        exact hdx rfl
      · rcases lt_trichotomy d y with hdy' | heq | hyd
        · exact crossing w x d y hw hx hd hy hwy hwx hxd hdy'
        · subst d
          exact hdy rfl
        · exact crossing w x y d hw hx hy hd (Ne.symm hdw) hwx hxy hyd
  have hab' : a ≠ b := fun h => hab (congrArg boundaryPoint h)
  have hac' : a ≠ c := fun h => hac (congrArg boundaryPoint h)
  have hbc' : b ≠ c := fun h => hbc (congrArg boundaryPoint h)
  rcases lt_trichotomy a b with habt | heq | hbat
  · rcases lt_trichotomy a c with hact | heq | hcat
    · rcases lt_trichotomy b c with hbct | heq | hcbt
      · exact extend a b c ha hb hc (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd) hac habt hbct
      · subst b
        exact hbc rfl
      · exact extend a c b ha hc hb (Ne.symm had) (Ne.symm hcd) (Ne.symm hbd) hab hact hcbt
    · exact hac (congrArg boundaryPoint heq)
    · rcases lt_trichotomy b c with hbct | heq | hcbt
      · exact lt_asymm (hcat.trans habt) hbct
      · subst b
        exact hbc rfl
      · exact extend c a b hc ha hb (Ne.symm hcd) (Ne.symm had) (Ne.symm hbd) (Ne.symm hbc) hcat habt
  · exact hab (congrArg boundaryPoint heq)
  · rcases lt_trichotomy a c with hact | heq | hcat
    · rcases lt_trichotomy b c with hbct | heq | hcbt
      · exact extend b a c hb ha hc (Ne.symm hbd) (Ne.symm had) (Ne.symm hcd) hbc hbat hact
      · subst b
        exact hbc rfl
      · exact lt_asymm (hbat.trans hact) hcbt
    · exact hac (congrArg boundaryPoint heq)
    · rcases lt_trichotomy b c with hbct | heq | hcbt
      · exact extend b c a hb hc ha (Ne.symm hbd) (Ne.symm hcd) (Ne.symm had) (Ne.symm hab) hbct hcat
      · subst b
        exact hbc rfl
      · exact extend c b a hc hb ha (Ne.symm hcd) (Ne.symm hbd) (Ne.symm had) (Ne.symm hac) hcbt hbat

private theorem exists_triangle_of_maximal {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    (hnc : NonCrossingFamily R) (hmax : IsMaximalPaperFamily R)
    {V : Set ℂ} (hV : V ∈ faces (chordUnion R)) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      V = interior (convexHull ℝ {a, b, c}) := by
  let K : NonemptyCompacts ClosedDisk := codedCompactsOfRelation R
  have hK : (K : Set ClosedDisk) = codedSet R := by
    exact hclosed.closure_eq
  have hto : toPlane K = chordUnion R := toPlane_eq_chordUnion_of_coe hdiag hK
  rw [← hto] at hV
  obtain ⟨x, hx, rfl⟩ := hV
  let z : ClosedDisk := ⟨x, hx.1⟩
  have hzK : z ∈ ((K : Set ClosedDisk)ᶜ) := by
    intro hz
    exact hx.2 ⟨z, hz, rfl⟩
  have hz : z ∈ (codedSet R)ᶜ := hK ▸ hzK
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    StableLaminationDimension.geomComponent_vertices hdiag hclosed hnc hz
  have hHull := StableLaminationDimension.geomComponent_closure_eq_convexHull hdiag hclosed hnc hz
  let S : Set ℂ := (Subtype.val : ClosedDisk → ℂ) ''
    closure (connectedComponentIn (codedSet R)ᶜ z)
  change closure (convexHull ℝ (S ∩ Metric.sphere (0 : ℂ) 1)) = S at hHull
  have hthree : S ∩ Metric.sphere (0 : ℂ) 1 ⊆
      {(boundaryPoint a : ℂ), (boundaryPoint b : ℂ), (boundaryPoint c : ℂ)} := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hy.1
    have hy1 : ‖(v : ℂ)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy.2
    obtain ⟨d, hd⟩ := exists_boundaryPoint_coe hy1
    have hv' : v = boundaryPoint d := Subtype.ext hd.symm
    subst v
    by_cases hda : (boundaryPoint d : ℂ) = boundaryPoint a
    · exact Or.inl hda
    by_cases hdb : (boundaryPoint d : ℂ) = boundaryPoint b
    · exact Or.inr (Or.inl hdb)
    by_cases hdc : (boundaryPoint d : ℂ) = boundaryPoint c
    · exact Or.inr (Or.inr hdc)
    have hda' : boundaryPoint d ≠ boundaryPoint a := fun h => hda (congrArg Subtype.val h)
    have hdb' : boundaryPoint d ≠ boundaryPoint b := fun h => hdb (congrArg Subtype.val h)
    have hdc' : boundaryPoint d ≠ boundaryPoint c := fun h => hdc (congrArg Subtype.val h)
    exact (no_fourth_vertex hdiag hz hmax ha hb hc hv hab hac (Ne.symm hda') hbc (Ne.symm hdb') (Ne.symm hdc')).elim
  have hab' : (boundaryPoint a : ℂ) ≠ boundaryPoint b := fun h => hab (Subtype.ext h)
  have hac' : (boundaryPoint a : ℂ) ≠ boundaryPoint c := fun h => hac (Subtype.ext h)
  have hbc' : (boundaryPoint b : ℂ) ≠ boundaryPoint c := fun h => hbc (Subtype.ext h)
  have haS : (boundaryPoint a : ℂ) ∈ S ∩ Metric.sphere (0 : ℂ) 1 :=
    ⟨⟨boundaryPoint a, ha, rfl⟩, by simpa [Metric.mem_sphere, dist_zero_right]
      using BrownianAux.norm_boundaryPoint a⟩
  have hbS : (boundaryPoint b : ℂ) ∈ S ∩ Metric.sphere (0 : ℂ) 1 :=
    ⟨⟨boundaryPoint b, hb, rfl⟩, by simpa [Metric.mem_sphere, dist_zero_right]
      using BrownianAux.norm_boundaryPoint b⟩
  have hcS : (boundaryPoint c : ℂ) ∈ S ∩ Metric.sphere (0 : ℂ) 1 :=
    ⟨⟨boundaryPoint c, hc, rfl⟩, by simpa [Metric.mem_sphere, dist_zero_right]
      using BrownianAux.norm_boundaryPoint c⟩
  have heq : S ∩ Metric.sphere (0 : ℂ) 1 =
      {(boundaryPoint a : ℂ), (boundaryPoint b : ℂ), (boundaryPoint c : ℂ)} := by
    apply Set.Subset.antisymm hthree
    intro y hy
    rcases hy with rfl | rfl | rfl
    · exact haS
    · exact hbS
    · exact hcS
  have hclosedHull : IsClosed (convexHull ℝ
      {(boundaryPoint a : ℂ), (boundaryPoint b : ℂ), (boundaryPoint c : ℂ)}) := by
    apply Set.Finite.isClosed_convexHull
    simp
  have hS : S = convexHull ℝ
      {(boundaryPoint a : ℂ), (boundaryPoint b : ℂ), (boundaryPoint c : ℂ)} := by
    rw [← hHull, heq, hclosedHull.closure_eq]
  have hface := image_connectedComponentIn_compl' K z hzK
  rw [hK] at hface
  refine ⟨(boundaryPoint a : ℂ), (boundaryPoint b : ℂ), (boundaryPoint c : ℂ),
    BrownianAux.norm_boundaryPoint a, BrownianAux.norm_boundaryPoint b,
    BrownianAux.norm_boundaryPoint c, hab', hbc', hac', ?_⟩
  rw [← hface, image_interior_closure hdiag hclosed hz]
  change interior S = _
  rw [hS]

/-- **Remark 2.6**: the Brownian lamination contains the circle and all its faces are triangles. -/
theorem main :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      Metric.sphere (0 : ℂ) 1 ⊆ chordUnion (minimalityChordRelation Z) ∧
        ∀ V ∈ faces (chordUnion (minimalityChordRelation Z)),
          ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
            V = interior (convexHull ℝ {a, b, c}) := by
  filter_upwards [Proposition2_5.main] with Z hZ
  obtain ⟨hto, hgeo, hmax⟩ := hZ
  let R := minimalityChordRelation Z
  have hdiag : ∀ t : unitInterval, (t, t) ∈ R := by
    intro t
    refine ⟨rfl, ?_⟩
    intro r h₁ h₂
    rw [min_self] at h₁
    rw [max_self] at h₂
    have hrt : r = t := le_antisymm h₂ h₁
    subst r
    exact le_rfl
  have hnc : NonCrossingFamily R := by
    intro p hp q hq
    exact (nonCrossingPair_iff_paperCompatible p q).mpr (hmax.1 p hp q hq)
  have hcoe : (brownianLamination Z : Set ClosedDisk) = codedSet R := by
    ext z
    constructor
    · intro hz
      have hz' : (z : ℂ) ∈ chordUnion R := by
        rw [← hto]
        exact ⟨z, hz, rfl⟩
      obtain ⟨p, hp, hz'⟩ := Set.mem_iUnion₂.mp hz'
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, hz'⟩)
    · intro hz
      have hz' : (z : ℂ) ∈ chordUnion R := by
        rcases hz with hz | hz
        · exact Set.mem_iUnion₂.mpr ⟨(0, 0), hdiag 0, hz⟩
        · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩
      rw [← hto] at hz'
      obtain ⟨w, hw, hzw⟩ := hz'
      exact Subtype.ext hzw ▸ hw
  have hclosed : IsClosed (codedSet R) := hcoe ▸ (brownianLamination Z).isCompact.isClosed
  constructor
  · intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    obtain ⟨t, ht⟩ := exists_boundaryPoint_coe hx1
    refine Set.mem_iUnion₂.mpr ⟨(t, t), hdiag t, ?_⟩
    change x ∈ segment ℝ (boundaryPoint t : ℂ) (boundaryPoint t : ℂ)
    rw [← ht, segment_same]
    exact Set.mem_singleton _
  · intro V hV
    exact exists_triangle_of_maximal hdiag hclosed hnc hmax hV

end StableLaminations.Proofs.Numbered.Remark2_6

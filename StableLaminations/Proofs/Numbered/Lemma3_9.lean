module

public import StableLaminations.DefsAux
public import BGW.Laminations.StableDimensionAuxFaces
public import BGW.Laminations.ChordCrossing

/-!
# Proof of `StableLaminations.lemma_3_9`

Helper declarations for the proof of `StableLaminations.lemma_3_9` (Lemma 3.9). The statement
itself is frozen in `StableLaminations.StatementsAux`, whose proof refers to the declarations of
this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Lemma3_9

/-- Coercion of `boundaryPoint` to `ℂ` agrees with `circlePoint`. -/
theorem boundaryPoint_coe (t : unitInterval) : (boundaryPoint t : ℂ) = circlePoint t := rfl

/-- Every `circlePoint` lies on the unit circle. -/
theorem norm_circlePoint (t : unitInterval) : ‖circlePoint t‖ = 1 :=
  BrownianAux.norm_boundaryPoint t

/-- Time zero maps to `1 : ℂ` on the unit circle. -/
theorem boundaryPoint_zero_coe : (boundaryPoint 0 : ℂ) = 1 := by
  change Complex.exp (-2 * Real.pi * Complex.I * (((0 : unitInterval) : ℝ) : ℂ)) = 1
  simp

/-- When `(0, 0)` belongs to `E`, the planar image of `codedSet E` is `chordUnion E`. -/
theorem image_codedSet_eq_chordUnion {E : Set (unitInterval × unitInterval)}
    (h0 : (0, 0) ∈ E) :
    Subtype.val '' codedSet E = chordUnion E := by
  ext x
  constructor
  · rintro ⟨z, hz | hz, rfl⟩
    · exact Set.mem_biUnion h0 hz
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hpE, hzp⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_biUnion hpE hzp
  · intro hx
    obtain ⟨p, hpE, hxp⟩ := Set.mem_iUnion₂.mp hx
    have hxD : x ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset
        (boundaryPoint p.1).2 (boundaryPoint p.2).2 hxp
    exact ⟨⟨x, hxD⟩, Or.inr (Set.mem_biUnion hpE hxp), rfl⟩

/-- When `cadlagCompacts Z` equals the raw `codedSet`, its planar image is `chordUnion`. -/
theorem toPlane_cadlagCompacts_eq_chordUnion (Z : D 1 ℝ)
    (hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z)) :
    toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) := by
  rw [toPlane, hcoe]
  exact image_codedSet_eq_chordUnion (cadlagChordRelation_refl Z 0)

/-- The disk complement of `toPlane K` is the planar image of the subtype complement of `K`. -/
theorem planeComplement_eq_image (K : NonemptyCompacts ClosedDisk) :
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

/-- Connected components of `D̄ \ toPlane K` are the planar images of subtype components of `Kᶜ`. -/
theorem image_connectedComponentIn_compl (K : NonemptyCompacts ClosedDisk)
    (z : ClosedDisk) (hz : z ∈ ((K : Set ClosedDisk)ᶜ)) :
    Subtype.val '' connectedComponentIn ((K : Set ClosedDisk)ᶜ) z =
      connectedComponentIn (Metric.closedBall (0 : ℂ) 1 \ toPlane K) (z : ℂ) := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ toPlane K
  have hS : S = Subtype.val '' ((K : Set ClosedDisk)ᶜ) := planeComplement_eq_image K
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

/-- Closure commutes with `Subtype.val ''` on components of `Kᶜ`. -/
theorem image_closure_connectedComponentIn_compl (K : NonemptyCompacts ClosedDisk)
    (z : ClosedDisk) (hz : z ∈ ((K : Set ClosedDisk)ᶜ)) :
    Subtype.val '' closure (connectedComponentIn ((K : Set ClosedDisk)ᶜ) z) =
      closure (connectedComponentIn (Metric.closedBall (0 : ℂ) 1 \ toPlane K) (z : ℂ)) := by
  rw [← image_connectedComponentIn_compl K z hz]
  have hclosed : IsClosed (Metric.closedBall (0 : ℂ) 1) := Metric.isClosed_closedBall
  exact (hclosed.isClosedEmbedding_subtypeVal.closure_image_eq _).symm

-- Copied from random-trees-lean, BGW/Laminations/StableDimensionAuxFaces.lean (private there).
private theorem norm_eq_one_iff_mem_range_boundaryPoint (z : ClosedDisk) :
    ‖(z : ℂ)‖ = 1 ↔ z ∈ Set.range boundaryPoint := by
  constructor
  · intro hz
    let a := Complex.arg (z : ℂ)
    have harg : Complex.exp ((a : ℂ) * Complex.I) = z := by
      simpa [a, hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    have ha₁ : a ≤ Real.pi := Complex.arg_le_pi _
    have ha₀ : -Real.pi < a := Complex.neg_pi_lt_arg _
    let b := if a ≤ 0 then a else a - 2 * Real.pi
    have hb : -2 * Real.pi ≤ b ∧ b ≤ 0 := by
      dsimp [b]
      split <;> constructor <;> linarith [Real.pi_pos]
    have hd : 0 < 2 * Real.pi := by positivity
    let u : unitInterval := ⟨-b / (2 * Real.pi), div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith)⟩
    refine ⟨u, Subtype.ext ?_⟩
    change Complex.exp (-2 * Real.pi * Complex.I * (u : ℝ)) = _
    have hu : (-2 * Real.pi * (u : ℝ) : ℝ) = b := by
      change -2 * Real.pi * (-b / (2 * Real.pi)) = b
      field_simp
    have hcast : -2 * (Real.pi : ℂ) * Complex.I * (u : ℝ) = (b : ℂ) * Complex.I := by
      rw [← hu]
      push_cast
      ring
    rw [hcast]
    by_cases h : a ≤ 0
    · simpa [b, h] using harg
    · rw [show b = a - 2 * Real.pi by simp [b, h]]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact harg
  · rintro ⟨u, rfl⟩
    exact BrownianAux.norm_boundaryPoint u

/-- The planar image of `Set.range boundaryPoint` is the unit circle. -/
theorem image_range_boundaryPoint :
    Subtype.val '' Set.range boundaryPoint = Metric.sphere (0 : ℂ) 1 := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (norm_eq_one_iff_mem_range_boundaryPoint z).mpr hz
  · intro hx
    have hxnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    let z : ClosedDisk := ⟨x, by
      rw [Metric.mem_closedBall, dist_zero_right, hxnorm]⟩
    exact ⟨z, (norm_eq_one_iff_mem_range_boundaryPoint z).mp hxnorm, rfl⟩

/-- The planar image of `stableFaceCircle Z z` is the intersection of the face closure with `𝕊¹`. -/
theorem image_stableFaceCircle (Z : D 1 ℝ) (z : ClosedDisk)
    (hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ)) :
    Subtype.val '' stableFaceCircle Z z =
      closure (connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ toPlane (cadlagCompacts Z)) (z : ℂ)) ∩
        Metric.sphere (0 : ℂ) 1 := by
  rw [stableFaceCircle, Set.image_inter Subtype.val_injective,
    image_closure_connectedComponentIn_compl _ z hz, image_range_boundaryPoint]

/-- Every face of a closed coded set containing the diagonal is open and convex in `ℂ`. -/
theorem isOpen_and_convex_face {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R)
    {K : NonemptyCompacts ClosedDisk} (hcoe : (K : Set ClosedDisk) = codedSet R)
    {U : Set ℂ} (hU : U ∈ faces (toPlane K)) :
    IsOpen U ∧ Convex ℝ U := by
  rcases hU with ⟨x₀, hx₀, rfl⟩
  let z : ClosedDisk := ⟨x₀, hx₀.1⟩
  have hzK : z ∈ ((K : Set ClosedDisk)ᶜ) := fun h => hx₀.2 ⟨z, h, rfl⟩
  have hzR : z ∈ (codedSet R)ᶜ := hcoe ▸ hzK
  let V : Set ClosedDisk := connectedComponentIn ((K : Set ClosedDisk)ᶜ) z
  have hUV : Subtype.val '' V =
      connectedComponentIn (Metric.closedBall (0 : ℂ) 1 \ toPlane K) x₀ :=
    image_connectedComponentIn_compl K z hzK
  have hball : Subtype.val '' V ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hwR : w ∈ (codedSet R)ᶜ := hcoe ▸ connectedComponentIn_subset _ _ hw
    have hle : ‖(w : ℂ)‖ ≤ 1 := by
      have h := w.2
      change dist (w : ℂ) 0 ≤ 1 at h
      rwa [dist_zero_right] at h
    have hlt : ‖(w : ℂ)‖ < 1 := lt_of_le_of_ne hle fun he => by
      obtain ⟨t, rfl⟩ := (norm_eq_one_iff_mem_range_boundaryPoint w).mp he
      exact hwR (Or.inr (Set.mem_biUnion (hdiag t) (left_mem_segment ℝ _ _)))
    simpa [Metric.mem_ball, dist_zero_right] using hlt
  rw [← hUV]
  constructor
  · let : LocallyPathConnectedSpace ClosedDisk :=
      (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    have hVopen : IsOpen V := K.isCompact.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨W, hW, hWpre⟩ := isOpen_induced_iff.mp hVopen
    have himg : Subtype.val '' V = W ∩ Metric.ball (0 : ℂ) 1 := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨by simpa [← hWpre] using hw, hball ⟨w, hw, rfl⟩⟩
      · rintro ⟨hyW, hyB⟩
        let w : ClosedDisk := ⟨y, Metric.ball_subset_closedBall hyB⟩
        have hwV : w ∈ V := by
          rw [← hWpre]
          exact hyW
        exact ⟨w, hwV, rfl⟩
    rw [himg]
    exact hW.inter Metric.isOpen_ball
  · apply convex_iff_segment_subset.mpr
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ y hy
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    let F : unitInterval → ClosedDisk := fun s =>
      ⟨AffineMap.lineMap (a : ℂ) (b : ℂ) (s : ℝ),
        (convex_closedBall (0 : ℂ) 1).segment_subset a.2 b.2
          (lineMap_mem_segment ℝ (a : ℂ) (b : ℂ) s.2)⟩
    have hFcont : Continuous F :=
      (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
    have hF0 : F 0 = a := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    have haB : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hball ⟨a, ha, rfl⟩
    have hbB : (b : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hball ⟨b, hb, rfl⟩
    have hFrange : Set.range F ⊆ ((K : Set ClosedDisk)ᶜ) := by
      rintro _ ⟨s, rfl⟩ hFsK
      have hFsR : F s ∈ codedSet R := hcoe ▸ hFsK
      have hFsB : (F s : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
        (convex_ball (0 : ℂ) 1).segment_subset haB hbB
          (lineMap_mem_segment ℝ (a : ℂ) (b : ℂ) s.2)
      have hnorm : ‖(F s : ℂ)‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hFsB
      rcases hFsR with h0 | hp
      · change (F s : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ) at h0
        rw [segment_same, Set.mem_singleton_iff] at h0
        exact hnorm.ne (h0 ▸ BrownianAux.norm_boundaryPoint 0)
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hp
        obtain ⟨hpR, hFsp⟩ := Set.mem_iUnion.mp hp
        by_cases hne : boundaryPoint p.1 = boundaryPoint p.2
        · change (F s : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hFsp
          rw [hne, segment_same, Set.mem_singleton_iff] at hFsp
          exact hnorm.ne (hFsp ▸ BrownianAux.norm_boundaryPoint p.2)
        · have hp_sub : chord p.1 p.2 ⊆ codedSet R := fun _ hx =>
            Or.inr (Set.mem_biUnion hpR hx)
          have haR : a ∈ connectedComponentIn (codedSet R)ᶜ z := hcoe ▸ ha
          have hbR : b ∈ connectedComponentIn (codedSet R)ᶜ z := hcoe ▸ hb
          have hza0 := StableLaminationDimension.mul_chordSide_nonneg_of_mem_closure_component
            hzR (subset_closure haR) hp_sub hne
          have hzb0 := StableLaminationDimension.mul_chordSide_nonneg_of_mem_closure_component
            hzR (subset_closure hbR) hp_sub hne
          have hcz : StableLaminationDimension.chordSide p z ≠ 0 := fun he =>
            hzR (hp_sub ((StableLaminationDimension.chordSide_eq_zero_iff hne z).mp he))
          have hca : StableLaminationDimension.chordSide p a ≠ 0 := fun he =>
            connectedComponentIn_subset _ _ haR
              (hp_sub ((StableLaminationDimension.chordSide_eq_zero_iff hne a).mp he))
          have hcb : StableLaminationDimension.chordSide p b ≠ 0 := fun he =>
            connectedComponentIn_subset _ _ hbR
              (hp_sub ((StableLaminationDimension.chordSide_eq_zero_iff hne b).mp he))
          have hza : 0 < StableLaminationDimension.chordSide p z *
              StableLaminationDimension.chordSide p a :=
            lt_of_le_of_ne hza0 (mul_ne_zero hcz hca).symm
          have hzb : 0 < StableLaminationDimension.chordSide p z *
              StableLaminationDimension.chordSide p b :=
            lt_of_le_of_ne hzb0 (mul_ne_zero hcz hcb).symm
          have hFs0 : StableLaminationDimension.chordSide p (F s) = 0 :=
            (StableLaminationDimension.chordSide_eq_zero_iff hne (F s)).mpr hFsp
          have hlin : StableLaminationDimension.chordSide p z *
              StableLaminationDimension.chordSide p (F s) =
              (1 - (s : ℝ)) * (StableLaminationDimension.chordSide p z *
                StableLaminationDimension.chordSide p a) +
              (s : ℝ) * (StableLaminationDimension.chordSide p z *
                StableLaminationDimension.chordSide p b) := by
            change StableLaminationDimension.chordSide p z *
              StableLaminationDimension.chordSide p (AffineMap.lineMap (a : ℂ) (b : ℂ) (s : ℝ)) = _
            rw [StableLaminationDimension.chordSide_lineMap]
            ring
          rw [hFs0, mul_zero] at hlin
          let m := min (StableLaminationDimension.chordSide p z *
              StableLaminationDimension.chordSide p a)
            (StableLaminationDimension.chordSide p z *
              StableLaminationDimension.chordSide p b)
          have hm : 0 < m := lt_min hza hzb
          have h1 : (1 - (s : ℝ)) * m ≤ (1 - (s : ℝ)) *
              (StableLaminationDimension.chordSide p z *
                StableLaminationDimension.chordSide p a) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr s.2.2)
          have h2 : (s : ℝ) * m ≤ (s : ℝ) *
              (StableLaminationDimension.chordSide p z *
                StableLaminationDimension.chordSide p b) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) s.2.1
          linarith
    have hsubV : Set.range F ⊆ V := by
      have hVa : connectedComponentIn ((K : Set ClosedDisk)ᶜ) a = V :=
        (connectedComponentIn_eq ha).symm
      rw [← hVa]
      exact (isPreconnected_range hFcont).subset_connectedComponentIn ⟨0, hF0⟩ hFrange
    exact ⟨F ⟨t, ht⟩, hsubV ⟨⟨t, ht⟩, rfl⟩, rfl⟩

/-- **Lemma 3.9.** For `1 < θ < 2`, almost surely, for every face `U` of `L(X^exc)`, with
`Γ = 𝕊¹ ∩ Ū`: (i) `U` is open and convex; (ii) `Γ` is not a singleton; (iii) `1 ∉ Γ`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ U ∈ faces (chordUnion (cadlagChordRelation Z)),
      (IsOpen U ∧ Convex ℝ U) ∧ (¬ ∃ x : ℂ, Metric.sphere (0 : ℂ) 1 ∩ closure U = {x}) ∧
        (1 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 ∩ closure U := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [levyExcLaw_endpoints_pos hθ', ae_leftLim_le_levyExcLaw hθ',
    ae_stableLaminationRegularity_levyExcLaw hθ,
    ae_stableFaceBoundary_characterization hθ] with Z ⟨hZ0, hpos, hZ1, _⟩ hj
      ⟨_, hmin, hafter, hbefore, hlocal⟩ ⟨hchar, _⟩ U hU
  have hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z) :=
    coe_cadlagCompacts Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal
  have hL : toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) :=
    toPlane_cadlagCompacts_eq_chordUnion Z hcoe
  rw [← hL] at hU
  have hopen_conv := isOpen_and_convex_face (cadlagChordRelation_refl Z) hcoe hU
  rcases hU with ⟨x₀, hx₀, rfl⟩
  let z : ClosedDisk := ⟨x₀, hx₀.1⟩
  have hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) := fun h => hx₀.2 ⟨z, h, rfl⟩
  obtain ⟨u, hu, hcirc⟩ := hchar z hz
  have hΓ : Metric.sphere (0 : ℂ) 1 ∩
      closure (connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ toPlane (cadlagCompacts Z)) (z : ℂ)) =
      Subtype.val '' (boundaryPoint '' faceBoundary Z u) := by
    rw [Set.inter_comm, ← image_stableFaceCircle Z z hz, hcirc]
  obtain ⟨hu₀, hv₁⟩ := StableLaminationDimension.face_jump_interior Z hZ0 hZ1 hpos hj hbefore hu
  refine ⟨hopen_conv, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    rw [hΓ] at hx
    let v := jumpLabelPoint Z u 1
    have huv : u < v := (isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hu).1
    have hu_mem : (boundaryPoint u : ℂ) ∈ ({x} : Set ℂ) := by
      rw [← hx]
      exact ⟨boundaryPoint u, ⟨u, left_mem_faceBoundary Z u, rfl⟩, rfl⟩
    have hv_mem : (boundaryPoint v : ℂ) ∈ ({x} : Set ℂ) := by
      rw [← hx]
      exact ⟨boundaryPoint v, ⟨v, jumpLabelPoint_mem_faceBoundary Z hZ1 hpos hj u 1, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hu_mem hv_mem
    have hbuv : boundaryPoint u = boundaryPoint v := Subtype.ext (hu_mem.trans hv_mem.symm)
    exact huv.ne (StableLaminationDimension.boundaryPoint_interior_inj ⟨hu₀, huv.trans hv₁⟩ hbuv)
  · rw [hΓ]
    rintro ⟨_, ⟨r, hr, rfl⟩, hr1⟩
    have hr₀ : 0 < r := hu₀.trans_le hr.1
    have hr₁ : r < 1 := hr.2.1.trans_lt hv₁
    have hbr0 : boundaryPoint r = boundaryPoint 0 :=
      Subtype.ext (hr1.trans boundaryPoint_zero_coe.symm)
    exact hr₀.ne' (StableLaminationDimension.boundaryPoint_interior_inj ⟨hr₀, hr₁⟩ hbr0)

end StableLaminations.Proofs.Numbered.Lemma3_9

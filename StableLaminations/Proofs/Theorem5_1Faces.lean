module

public import StableLaminations.Defs

/-!
# Proof of Theorem 5.1 (faces)

The face-circle dimension theorem is transferred from the closed-disk subtype to the complex
plane using the canonical subtype embedding.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations.Proofs.Theorem5_1Faces

private theorem planeComplement_eq_image (K : NonemptyCompacts ClosedDisk) :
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

private theorem image_connectedComponentIn_compl (K : NonemptyCompacts ClosedDisk)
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


private theorem image_closure_connectedComponentIn_compl (K : NonemptyCompacts ClosedDisk)
    (z : ClosedDisk) (hz : z ∈ ((K : Set ClosedDisk)ᶜ)) :
    Subtype.val '' closure (connectedComponentIn ((K : Set ClosedDisk)ᶜ) z) =
      closure (connectedComponentIn (Metric.closedBall (0 : ℂ) 1 \ toPlane K) (z : ℂ)) := by
  rw [← image_connectedComponentIn_compl K z hz]
  have hclosed : IsClosed (Metric.closedBall (0 : ℂ) 1) := Metric.isClosed_closedBall
  exact (hclosed.isClosedEmbedding_subtypeVal.closure_image_eq _).symm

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
    rw [boundaryPoint, Complex.norm_exp]
    simp

private theorem image_range_boundaryPoint :
    Subtype.val '' Set.range boundaryPoint = Metric.sphere (0 : ℂ) 1 := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_eq_one_iff_mem_range_boundaryPoint z |>.mpr hz
  · intro hx
    have hxnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    let z : ClosedDisk := ⟨x, by
      rw [Metric.mem_closedBall, dist_zero_right, hxnorm]⟩
    exact ⟨z, norm_eq_one_iff_mem_range_boundaryPoint z |>.mp hxnorm, rfl⟩

private theorem image_stableFaceCircle (Z : D 1 ℝ) (z : ClosedDisk)
    (hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ)) :
    Subtype.val '' stableFaceCircle Z z =
      closure (connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ toPlane (cadlagCompacts Z)) (z : ℂ)) ∩
        Metric.sphere (0 : ℂ) 1 := by
  rw [stableFaceCircle, Set.image_inter Subtype.val_injective,
    image_closure_connectedComponentIn_compl _ z hz, image_range_boundaryPoint]

/-- **Theorem 5.1**, faces (`1 < θ < 2`): a.s. every face `V` has
`dim (V̄ ∩ 𝕊¹) = 1/θ`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ V ∈ faces (toPlane (cadlagCompacts Z)),
      dimH (closure V ∩ Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (1 / θ) := by
  filter_upwards [ae_stableFaceCircle_dimH hθ] with Z hZ
  intro V hV
  rcases hV with ⟨x, hx, rfl⟩
  let z : ClosedDisk := ⟨x, hx.1⟩
  have hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) := by
    intro hzK
    exact hx.2 ⟨z, hzK, rfl⟩
  rw [← image_stableFaceCircle Z z hz, isometry_subtype_coe.dimH_image]
  exact hZ z hz

end StableLaminations.Proofs.Theorem5_1Faces

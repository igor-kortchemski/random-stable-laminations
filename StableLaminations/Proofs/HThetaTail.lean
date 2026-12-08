module

public import StableLaminations.Defs

/-!
# Proof of the regularly varying tail case of `(H_θ)`

Helper declarations for the proof of the regularly varying tail case of `(H_θ)`. The statement itself is frozen in
`StableLaminations.Statements` (`StableLaminations.hTheta_of_tail`), whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations.Proofs.HThetaTail

/-- The two cases of `(H_θ)` stated after its definition, regularly varying tail: a critical `μ`
with `μ 1 = 0` and `P[X ≥ j] = j^{-θ} L(j)` for `j ≥ 1`, `L` slowly varying, satisfies
`HTheta μ θ`. -/
theorem main {μ : PMF ℕ} {θ : ℝ} (hμ1 : μ 1 = 0) (hc : IsCritical μ)
    (hθ : 1 < θ ∧ θ ≤ 2) {L : ℝ → ℝ} (hmeas : Measurable L) (hnn : ∀ x, 0 < x → 0 ≤ L x)
    (hL : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (htail : ∀ j : ℕ, 1 ≤ j → (μ.toMeasure (Set.Ici j)).toReal = (j : ℝ) ^ (-θ) * L j) :
    HTheta μ θ := by
  refine ⟨hμ1, ?_⟩
  exact Attraction.exists_stableDomain_of_tail hc (by simp [hμ1]) hθ hmeas hnn hL htail

end StableLaminations.Proofs.HThetaTail

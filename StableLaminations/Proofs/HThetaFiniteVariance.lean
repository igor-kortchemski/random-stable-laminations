module

public import StableLaminations.Defs
public import BGW.StableTrees.Attraction.Defs

/-!
# Proof of the finite-variance case of `(H_θ)`

Helper declarations for the proof of the finite-variance case of `(H_θ)`. The statement itself is frozen in
`StableLaminations.Statements` (`StableLaminations.hTheta_of_finiteVariance`), whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations

namespace Proofs.HThetaFiniteVariance

/-- The two cases of `(H_θ)` stated after its definition, finite variance (`θ = 2`): a critical
`μ` with `μ 1 = 0` and finite second moment satisfies `HTheta μ 2`. -/
theorem main {μ : PMF ℕ} (hμ1 : μ 1 = 0) (hc : IsCritical μ)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure) : HTheta μ 2 := by
  refine ⟨hμ1, Attraction.norming (stepLaw μ) 2, ?_⟩
  exact Attraction.stableDomain_norming_finiteVariance hc (by simp [hμ1]) hfin

end Proofs.HThetaFiniteVariance

end StableLaminations

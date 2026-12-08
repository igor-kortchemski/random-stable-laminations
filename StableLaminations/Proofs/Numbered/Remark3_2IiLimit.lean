module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Remark3_2Ii
public import StableLaminations.Proofs.HThetaFiniteVariance
public import StableLaminations.Proofs.Theorem3_1Brownian

/-!
# Proof of `StableLaminations.remark_3_2_ii_limit`

Helper declarations for the proof of `StableLaminations.remark_3_2_ii_limit` (Remark 3.2 (ii),
convergence via Theorem 3.1). The statement itself is frozen in `StableLaminations.StatementsAux`,
whose proof refers to the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark3_2IiLimit

/-- **Remark 3.2 (ii)**, limit: for the law `μ` of (ii), Theorem 3.1 applies, so uniform dissections
of `P_{n+1}` converge in distribution to `L(e)`. -/
theorem main (μ : PMF ℕ) (h0 : μ 0 = ENNReal.ofReal (2 - Real.sqrt 2))
    (h1 : μ 1 = 0) (hi : ∀ i, 2 ≤ i → μ i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1))) :
    ∃ hZ : ∀ k, 0 < dissectionNormalizer μ (k + 2),
      Tendsto (fun k => boltzmannDissectionLaw μ (k + 2) (hZ k)) atTop
        (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  obtain rfl := Remark3_2Ii.eq_geometricTailCriticalOffspring μ h0 h1 hi
  have hZ : ∀ k, 0 < dissectionNormalizer geometricTailCriticalOffspring (k + 2) :=
    fun k => dissectionNormalizer_geometricTailOffspring_pos geometricTailCriticalParam_mem
      (by omega)
  have hH : HTheta geometricTailCriticalOffspring 2 :=
    Proofs.HThetaFiniteVariance.main
      (geometricTailOffspring_one geometricTailCriticalParam_mem)
      isCritical_geometricTailCriticalOffspring
      memLp_geometricTailCriticalOffspring
  exact ⟨hZ, Proofs.Theorem3_1Brownian.main (q := fun k => k + 2) hH (tendsto_add_atTop_nat 2) hZ⟩

end StableLaminations.Proofs.Numbered.Remark3_2IiLimit

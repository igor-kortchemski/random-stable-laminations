module

public import StableLaminations.DefsAux
public import BGW.Laminations.UniformDissection
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of `StableLaminations.remark_3_2_ii`

Helper declarations for the proof of `StableLaminations.remark_3_2_ii` (Remark 3.2 (ii)). The
statement itself is frozen in `StableLaminations.StatementsAux`, whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark3_2Ii

private theorem geometricTailCriticalParam_eq :
    geometricTailCriticalParam = (2 - Real.sqrt 2) / 2 := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold geometricTailCriticalParam
  apply mul_right_cancel₀ hs0
  calc
    (1 - (Real.sqrt 2)⁻¹) * Real.sqrt 2
        = Real.sqrt 2 - (Real.sqrt 2)⁻¹ * Real.sqrt 2 := by ring
    _ = Real.sqrt 2 - 1 := by rw [inv_mul_cancel₀ hs0]
    _ = Real.sqrt 2 - Real.sqrt 2 ^ 2 / 2 := by rw [hsq]; norm_num
    _ = (2 - Real.sqrt 2) / 2 * Real.sqrt 2 := by ring

/-- The offspring law of Remark 3.2 (ii) is `geometricTailCriticalOffspring`. -/
theorem eq_geometricTailCriticalOffspring (μ : PMF ℕ)
    (h0 : μ 0 = ENNReal.ofReal (2 - Real.sqrt 2)) (h1 : μ 1 = 0)
    (hi : ∀ i, 2 ≤ i → μ i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1))) :
    μ = geometricTailCriticalOffspring := by
  ext i
  rcases i with _ | _ | k
  · rw [h0, geometricTailCriticalOffspring, geometricTailOffspring_zero]
    congr 1
    have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hden : 1 - geometricTailCriticalParam ≠ 0 := by
      rw [show 1 - geometricTailCriticalParam = (Real.sqrt 2)⁻¹ by
        unfold geometricTailCriticalParam; ring]
      exact inv_ne_zero hs0
    rw [eq_div_iff hden]
    calc
      (2 - Real.sqrt 2) * (1 - geometricTailCriticalParam)
          = 2 * (Real.sqrt 2)⁻¹ - Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by
            unfold geometricTailCriticalParam; ring
      _ = 2 * (Real.sqrt 2)⁻¹ - 1 := by rw [mul_inv_cancel₀ hs0]
      _ = 1 - 2 * geometricTailCriticalParam := by
            unfold geometricTailCriticalParam; ring
  · rw [h1, geometricTailCriticalOffspring, geometricTailOffspring_one]
  · rw [hi (k + 2) (by omega), geometricTailCriticalOffspring, geometricTailOffspring_add_two,
      geometricTailCriticalParam_eq]
    congr 2

/-- **Remark 3.2 (ii)**, uniform dissections: for `μ_0 = 2 - √2`, `μ_1 = 0` and
`μ_i = ((2 - √2)/2)^{i-1}` (`i ≥ 2`), `P^μ_n` is the uniform law on the dissections of `P_{n+1}`. -/
theorem main (μ : PMF ℕ) (h0 : μ 0 = ENNReal.ofReal (2 - Real.sqrt 2)) (h1 : μ 1 = 0)
    (hi : ∀ i, 2 ≤ i → μ i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1))) {n : ℕ}
    (hn : 2 ≤ n) (h : 0 < dissectionNormalizer μ n) :
    dissectionPMF μ n h = uniformDissectionPMF n := by
  obtain rfl := eq_geometricTailCriticalOffspring μ h0 h1 hi
  exact dissectionPMF_geometricTailOffspring_eq_uniform geometricTailCriticalParam_mem hn

end StableLaminations.Proofs.Numbered.Remark3_2Ii

module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Remark3_2I
public import StableLaminations.Proofs.HThetaFiniteVariance
public import StableLaminations.Proofs.Theorem3_1Brownian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Tactic.NormNum

/-!
# Proof of `StableLaminations.remark_3_2_i_limit`

Helper declarations for the proof of `StableLaminations.remark_3_2_i_limit` (Remark 3.2 (i),
Aldous' theorem via Theorem 3.1). The statement itself is frozen in
`StableLaminations.StatementsAux`, whose proof refers to the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark3_2ILimit

private theorem isCritical_of_binary (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) :
    IsCritical μ := by
  rw [IsCritical, tsum_eq_single 2]
  · rw [h2]
    exact ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  · intro j hj2
    by_cases hj0 : j = 0
    · subst j
      simp
    · rw [Remark3_2I.apply_eq_zero_of_ne μ h0 h2 hj0 hj2, mul_zero]

private theorem memLp_of_binary (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) :
    MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure := by
  refine (memLp_const (2 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
  rw [ae_iff, PMF.toMeasure_apply_eq_tsum, ENNReal.tsum_eq_zero]
  intro j
  by_cases hj : j ∈ {a : ℕ | ¬ ‖(a : ℝ)‖ ≤ 2}
  · rw [Set.indicator_of_mem hj]
    apply Remark3_2I.apply_eq_zero_of_ne μ h0 h2
    · rintro rfl
      norm_num at hj
    · rintro rfl
      norm_num at hj
  · rw [Set.indicator_of_notMem hj]

private def binaryComb : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | m + 1 => PlaneTree.node [PlaneTree.leaf, binaryComb m]

private theorem degrees_binaryComb_zero : (binaryComb 0).degrees = [0] := by
  simp [binaryComb, PlaneTree.leaf]

private theorem degrees_binaryComb_succ (m : ℕ) :
    (binaryComb (m + 1)).degrees = 2 :: 0 :: (binaryComb m).degrees := by
  simp [binaryComb, PlaneTree.leaf]

private theorem degreeCount_zero_binaryComb : ∀ m : ℕ, (binaryComb m).degreeCount 0 = m + 1
  | 0 => by rw [PlaneTree.degreeCount, degrees_binaryComb_zero]; rfl
  | m + 1 => by
    change (binaryComb (m + 1)).degrees.count 0 = (m + 1) + 1
    rw [degrees_binaryComb_succ,
      show (2 :: 0 :: (binaryComb m).degrees).count 0 =
        (0 :: (binaryComb m).degrees).count 0 by simp,
      show (0 :: (binaryComb m).degrees).count 0 =
        (binaryComb m).degrees.count 0 + 1 by simp]
    exact congrArg (· + 1) (degreeCount_zero_binaryComb m)

private theorem degreeCount_one_binaryComb : ∀ m : ℕ, (binaryComb m).degreeCount 1 = 0
  | 0 => by rw [PlaneTree.degreeCount, degrees_binaryComb_zero]; rfl
  | m + 1 => by
    change (binaryComb (m + 1)).degrees.count 1 = 0
    rw [degrees_binaryComb_succ,
      show (2 :: 0 :: (binaryComb m).degrees).count 1 =
        (0 :: (binaryComb m).degrees).count 1 by simp,
      show (0 :: (binaryComb m).degrees).count 1 =
        (binaryComb m).degrees.count 1 by simp]
    exact degreeCount_one_binaryComb m

private theorem mem_degrees_binaryComb :
    ∀ {m d : ℕ}, d ∈ (binaryComb m).degrees → d = 0 ∨ d = 2
  | 0, d, hd => by
    rw [degrees_binaryComb_zero, List.mem_singleton] at hd
    exact Or.inl hd
  | m + 1, d, hd => by
    rw [degrees_binaryComb_succ, List.mem_cons, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact mem_degrees_binaryComb hd

private theorem dissectionNormalizer_pos_of_binary (μ : PMF ℕ)
    (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) (k : ℕ) :
    0 < dissectionNormalizer μ (k + 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩
  have hμ0 : μ 0 ≠ 0 := by rw [h0]; exact h12
  rw [← leafOnlyNormalizer_pos_iff_dissection μ hμ0 (by omega : 2 ≤ k + 2),
    LocallyFinite.leafOnlyNormalizer_pos_iff]
  refine ⟨⟨binaryComb (k + 1), degreeCount_zero_binaryComb (k + 1),
    degreeCount_one_binaryComb (k + 1)⟩, ?_⟩
  rw [LocallyFinite.leafOnlyWeight_def, PlaneTree.weight_ne_zero_iff]
  intro d hd
  rcases mem_degrees_binaryComb hd with rfl | rfl
  · exact hμ0
  · rw [h2]; exact h12

/-- **Remark 3.2 (i)**, Aldous' theorem: for `μ_0 = μ_2 = 1/2`, Theorem 3.1 applies, so uniform
triangulations of `P_{n+1}` converge in distribution to `L(e)`. -/
theorem main (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) :
    ∃ hZ : ∀ k, 0 < dissectionNormalizer μ (k + 2),
      Tendsto (fun k => boltzmannDissectionLaw μ (k + 2) (hZ k)) atTop
        (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  have hZ : ∀ k, 0 < dissectionNormalizer μ (k + 2) :=
    dissectionNormalizer_pos_of_binary μ h0 h2
  have hμ1 : μ 1 = 0 :=
    Remark3_2I.apply_eq_zero_of_ne μ h0 h2 one_ne_zero (by decide)
  have hH : HTheta μ 2 :=
    Proofs.HThetaFiniteVariance.main hμ1 (isCritical_of_binary μ h0 h2)
      (memLp_of_binary μ h0 h2)
  exact ⟨hZ, Proofs.Theorem3_1Brownian.main (q := fun k => k + 2) hH (tendsto_add_atTop_nat 2) hZ⟩

end StableLaminations.Proofs.Numbered.Remark3_2ILimit

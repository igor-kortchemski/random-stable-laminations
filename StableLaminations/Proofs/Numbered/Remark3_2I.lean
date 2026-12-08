module

public import StableLaminations.DefsAux
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Proof of `StableLaminations.remark_3_2_i`

Helper declarations for the proof of `StableLaminations.remark_3_2_i` (Remark 3.2 (i)). The
statement itself is frozen in `StableLaminations.StatementsAux`, whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark3_2I

/-- Under `μ 0 = 1 / 2` and `μ 2 = 1 / 2`, all other offspring probabilities vanish. -/
theorem apply_eq_zero_of_ne (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2)
    {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) : μ k = 0 := by
  have hsum : ∑ i ∈ ({0, 2} : Finset ℕ), μ i = 1 := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), h0, h2, ENNReal.add_halves]
  have hcompl : ∑' i : ↥(({0, 2} : Finset ℕ) : Set ℕ)ᶜ, μ i = 0 := by
    apply (ENNReal.add_right_inj ENNReal.one_ne_top).mp
    calc
      1 + ∑' i : ↥(({0, 2} : Finset ℕ) : Set ℕ)ᶜ, μ i
          = ∑ i ∈ ({0, 2} : Finset ℕ), μ i +
              ∑' i : ↥(({0, 2} : Finset ℕ) : Set ℕ)ᶜ, μ i := by rw [hsum]
      _ = ∑' i, μ i := ENNReal.sum_add_tsum_compl _ _
      _ = 1 + 0 := by rw [μ.tsum_coe, add_zero]
  have hk : k ∈ (({0, 2} : Finset ℕ) : Set ℕ)ᶜ := by
    simp [hk0, hk2]
  exact ENNReal.tsum_eq_zero.mp hcompl ⟨k, hk⟩

-- Copied from random-trees-lean, BGW/Combinatorics/Dissection/Law.lean (private there).
private theorem two_le_faceDegree_sub_one_aux {n : ℕ} (hn : 2 ≤ n)
    {D : PolygonDissection n} {F : Finset (Dart n)}
    (hF : F ∈ BGW.Combinatorics.Dissection.faces D) :
    2 ≤ faceDegree F - 1 := by
  have hm : faceDegree F - 1 ∈
      (BGW.Combinatorics.Dissection.faces D).1.map (fun G => faceDegree G - 1) :=
    Multiset.mem_map.mpr ⟨F, Finset.mem_def.mpr hF, rfl⟩
  have hc0 : (dualDegreeMultiset D).count 0 = n := by
    rw [← degrees_dualTree hn D]
    simpa only [BGW.PlaneTree.degreeCount, Multiset.coe_count] using
      degreeCount_zero_dualTree hn D
  have hc1 : (dualDegreeMultiset D).count 1 = 0 := by
    rw [← degrees_dualTree hn D]
    simpa only [BGW.PlaneTree.degreeCount, Multiset.coe_count] using
      degreeCount_one_dualTree hn D
  rw [dualDegreeMultiset, Multiset.count_add, Multiset.count_replicate, ite_eq_left_of_eq_true _ _ (eq_self 0)] at hc0
  rw [dualDegreeMultiset, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right_of_eq_false _ _ (by decide : ((0 : ℕ) = 1) = False)] at hc1
  have hz :
      ((BGW.Combinatorics.Dissection.faces D).1.map (fun G => faceDegree G - 1)).count 0 = 0 := by
    omega
  have ho :
      ((BGW.Combinatorics.Dissection.faces D).1.map (fun G => faceDegree G - 1)).count 1 = 0 := by
    omega
  have hne0 : faceDegree F - 1 ≠ 0 := fun h => by
    have hm0 : (0 : ℕ) ∈
        (BGW.Combinatorics.Dissection.faces D).1.map (fun G => faceDegree G - 1) := by
      rw [Multiset.mem_map]
      exact ⟨F, Finset.mem_def.mpr hF, h⟩
    exact Multiset.count_eq_zero.mp hz hm0
  have hne1 : faceDegree F - 1 ≠ 1 := fun h => by
    have hm1 : (1 : ℕ) ∈
        (BGW.Combinatorics.Dissection.faces D).1.map (fun G => faceDegree G - 1) := by
      rw [Multiset.mem_map]
      exact ⟨F, Finset.mem_def.mpr hF, h⟩
    exact Multiset.count_eq_zero.mp ho hm1
  omega

private theorem dissectionWeight_eq_ite (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2)
    {n : ℕ} (hn : 2 ≤ n) (E : PolygonDissection n)
    [Decidable (∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3)] :
    dissectionWeight μ E =
      if ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3 then
        (1 / 2 : ℝ≥0∞) ^ (n - 1)
      else 0 := by
  split_ifs with htri
  · have hcard : (BGW.Combinatorics.Dissection.faces E).card = n - 1 := by
      calc
        (BGW.Combinatorics.Dissection.faces E).card
            = ∑ _F ∈ BGW.Combinatorics.Dissection.faces E, 1 :=
              Finset.card_eq_sum_ones _
        _ = ∑ F ∈ BGW.Combinatorics.Dissection.faces E, (faceDegree F - 2) :=
              Finset.sum_congr rfl fun F hF => by rw [htri F hF]
        _ = n - 1 := sum_faceDegree_sub_two hn E
    rw [dissectionWeight, Finset.prod_eq_pow_card fun F hF => by rw [htri F hF, h2], hcard]
  · obtain ⟨F, hF'⟩ := Classical.not_forall.mp htri
    rw [Classical.not_imp] at hF'
    obtain ⟨hF, hne3⟩ := hF'
    have hdeg : 2 ≤ faceDegree F - 1 := two_le_faceDegree_sub_one_aux hn hF
    have hμ0 : μ (faceDegree F - 1) = 0 :=
      apply_eq_zero_of_ne μ h0 h2 (by omega) (by omega)
    rw [dissectionWeight]
    exact Finset.prod_eq_zero hF hμ0

/-- **Remark 3.2 (i)**, uniform triangulations: for `μ_0 = μ_2 = 1/2`, `P^μ_n` is the uniform law
on the triangulations of `P_{n+1}` (dissections all of whose faces have degree `3`). -/
theorem main (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < dissectionNormalizer μ n) (Dn : PolygonDissection n) :
    letI : DecidablePred fun E : PolygonDissection n =>
        ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3 := Classical.decPred _
    dissectionPMF μ n h Dn =
      if ∀ F ∈ BGW.Combinatorics.Dissection.faces Dn, faceDegree F = 3 then
        ((Finset.univ.filter fun E : PolygonDissection n =>
          ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞)⁻¹
      else 0 := by
  let _ : DecidablePred fun E : PolygonDissection n =>
      ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3 := Classical.decPred _
  change dissectionPMF μ n h Dn =
    if ∀ F ∈ BGW.Combinatorics.Dissection.faces Dn, faceDegree F = 3 then
      ((Finset.univ.filter fun E : PolygonDissection n =>
        ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞)⁻¹
    else 0
  have hnorm : dissectionNormalizer μ n =
      ((Finset.univ.filter fun E : PolygonDissection n =>
        ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞) *
        (1 / 2 : ℝ≥0∞) ^ (n - 1) := by
    rw [dissectionNormalizer]
    calc
      ∑ E : PolygonDissection n, dissectionWeight μ E
          = ∑ E : PolygonDissection n,
              if ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3 then
                (1 / 2 : ℝ≥0∞) ^ (n - 1)
              else 0 :=
            Finset.sum_congr rfl fun E _ => dissectionWeight_eq_ite μ h0 h2 hn E
      _ = ((Finset.univ.filter fun E : PolygonDissection n =>
            ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞) *
            (1 / 2 : ℝ≥0∞) ^ (n - 1) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [dissectionPMF_apply, dissectionWeight_eq_ite μ h0 h2 hn Dn, hnorm]
  split_ifs with hDn
  · have hc0 : (1 / 2 : ℝ≥0∞) ^ (n - 1) ≠ 0 :=
      pow_ne_zero (n - 1) (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩)
    have hctop : (1 / 2 : ℝ≥0∞) ^ (n - 1) ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero)
    calc
      (1 / 2 : ℝ≥0∞) ^ (n - 1) /
          (((Finset.univ.filter fun E : PolygonDissection n =>
            ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞) *
            (1 / 2 : ℝ≥0∞) ^ (n - 1))
          = 1 * (1 / 2 : ℝ≥0∞) ^ (n - 1) /
              (((Finset.univ.filter fun E : PolygonDissection n =>
                ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞) *
                (1 / 2 : ℝ≥0∞) ^ (n - 1)) := by rw [one_mul]
      _ = 1 / ((Finset.univ.filter fun E : PolygonDissection n =>
            ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞) :=
            ENNReal.mul_div_mul_right _ _ hc0 hctop
      _ = ((Finset.univ.filter fun E : PolygonDissection n =>
            ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞)⁻¹ :=
            one_div _
  · exact ENNReal.zero_div

end StableLaminations.Proofs.Numbered.Remark3_2I

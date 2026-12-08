module

public import StableLaminations.DefsAux
public import BGW.Laminations.ConditionedLeafClock

/-!
# Proof of `StableLaminations.theorem_3_3_i`

Helper declarations for the proof of `StableLaminations.theorem_3_3_i`. The statement itself is frozen in
`StableLaminations.StatementsAux`, whose proof refers to the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Theorem3_3I

noncomputable section

/-- Counting `-1` letters in a prefix of the Łukasiewicz word counts degree-zero vertices in the
same prefix of the degree word. -/
theorem count_take_increments (t : PlaneTree) (i : ℕ) :
    (t.increments.take i).count (-1) = (t.degrees.take i).count 0 := by
  -- Copied from random-trees-lean, BGW/Laminations/ConditionedLeafClock.lean (private there).
  have hmapcount (l : List ℕ) (j : ℕ) :
      ((l.map fun d : ℕ => (d : ℤ) - 1).take j).count (-1) = (l.take j).count 0 := by
    induction l generalizing j with
    | nil => simp
    | cons d l ih =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.map_cons, List.take_succ_cons]
        rw [List.count_cons, List.count_cons, ih j]
        by_cases hd : d = 0
        · subst d
          simp
        · have hd' : (d : ℤ) - 1 ≠ -1 := by omega
          simp [hd, hd']
  exact hmapcount t.degrees i

/-- The number of `-1` letters in the Łukasiewicz word is the number of leaves. -/
theorem count_increments (t : PlaneTree) :
    t.increments.count (-1) = t.degrees.count 0 := by
  have hi : t.increments.take t.size = t.increments := by
    rw [← PlaneTree.length_increments, List.take_length]
  have hd : t.degrees.take t.size = t.degrees := by
    rw [← PlaneTree.length_degrees, List.take_length]
  simpa only [hi, hd] using count_take_increments t t.size

/-- Under exact leaf-count conditioning, the library leaf-clock error is the paper's deviation
with denominator one more than the number of leaves. -/
theorem leafClockError_eq_leafClockDeviation (t : PlaneTree) {q : ℕ}
    (hq : t.degrees.count 0 = q) :
    leafClockError t.increments = leafClockDeviation t ((q : ℝ) + 1) := by
  unfold leafClockError leafClockDeviation
  congr 1 with s
  rw [coe_excursionLeafTime, excursionLeafCount, count_take_increments, count_increments,
    PlaneTree.length_increments, hq]

/-- Copied from random-trees-lean, BGW/Laminations/ConditionedLeafClock.lean (private there). -/
private theorem prefix_denominator_bound {M L q : ℕ} (hq : 0 < q)
    (hML : M ≤ L) (hLM : L ≤ M + 1) (hLq : L ≤ q) :
    |(M : ℝ) / (q + 1) - (L : ℝ) / q| ≤ 2 / (q + 1) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have hMLR : (M : ℝ) ≤ L := by exact_mod_cast hML
  have hLMR : (L : ℝ) ≤ M + 1 := by exact_mod_cast hLM
  have hLqR : (L : ℝ) ≤ q := by exact_mod_cast hLq
  rw [abs_sub_le_iff]
  constructor <;> field_simp <;> nlinarith

/-- Changing the leaf-clock denominator from `q + 1` to `q` costs at most `2 / (q + 1)`. -/
theorem leafClockDeviation_le_leafClockError_add (t : PlaneTree) {q : ℕ}
    (hq : t.degrees.count 0 = q) (hqpos : 0 < q) :
    leafClockDeviation t (q : ℝ) ≤ leafClockError t.increments + 2 / ((q : ℝ) + 1) := by
  apply ciSup_le
  intro s
  let M := (t.degrees.take ⌊(t.size : ℝ) * (s : ℝ)⌋₊).count 0
  have hM : M ≤ q := by
    rw [← hq]
    exact (List.take_sublist _ t.degrees).count_le 0
  have hden : |(M : ℝ) / ((q : ℝ) + 1) - (M : ℝ) / (q : ℝ)| ≤
      2 / ((q : ℝ) + 1) := by
    exact prefix_denominator_bound hqpos le_rfl (Nat.le_succ M) hM
  have htime : (excursionLeafTime t.increments ⌊(t.size : ℝ) * (s : ℝ)⌋₊ : ℝ) =
      (M : ℝ) / ((q : ℝ) + 1) := by
    rw [coe_excursionLeafTime, excursionLeafCount, count_take_increments, count_increments, hq]
  have hE : |(M : ℝ) / ((q : ℝ) + 1) - (s : ℝ)| ≤ leafClockError t.increments := by
    rw [← htime]
    simpa only [PlaneTree.length_increments] using
      abs_excursionLeafTime_sub_le_leafClockError t.increments s
  change |(M : ℝ) / (q : ℝ) - (s : ℝ)| ≤ _
  calc
    |(M : ℝ) / (q : ℝ) - (s : ℝ)| =
        |((M : ℝ) / ((q : ℝ) + 1) - (s : ℝ)) +
          ((M : ℝ) / (q : ℝ) - (M : ℝ) / ((q : ℝ) + 1))| := by congr 1; ring
    _ ≤ |(M : ℝ) / ((q : ℝ) + 1) - (s : ℝ)| +
        |(M : ℝ) / (q : ℝ) - (M : ℝ) / ((q : ℝ) + 1)| := abs_add_le _ _
    _ ≤ leafClockError t.increments + 2 / ((q : ℝ) + 1) := by
      exact add_le_add hE (by simpa only [abs_sub_comm] using hden)

/-- **Theorem 3.3 (i)**. -/
theorem main {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)
        {τ | ε < leafClockDeviation (toPlaneTree τ) (q k)}) atTop (𝓝 0) := by
  have hlib := BGW.Laminations.tendsto_leafClockError_cond_leafCount hH.2 hq hadm (half_pos hε)
  have hden : Tendsto (fun k => (q k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hq)
  have hcorr : Tendsto (fun k => 2 / ((q k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hreal : Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
      {τ | ε < leafClockDeviation (toPlaneTree τ) (q k)}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlib
    filter_upwards [hq.eventually_ge_atTop 1,
      hcorr.eventually (Iio_mem_nhds (half_pos hε))] with k hk hkc
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    have hleaf : ∀ᵐ τ ∂(leafTreeLaw μ (q k) : Measure LocallyFinite.Tree),
        τ ∈ LocallyFinite.leafCountEvent (q k) := by
      rw [coe_leafTreeLaw (hadm k)]
      exact ProbabilityTheory.ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent (q k))
    filter_upwards [hleaf] with τ hτ hbad
    obtain ⟨t, rfl, ht⟩ := hτ
    rw [toPlaneTree_toLocallyFinite] at hbad ⊢
    have hb := leafClockDeviation_le_leafClockError_add t ht (lt_of_lt_of_le Nat.zero_lt_one hk)
    change ε < leafClockDeviation t (q k : ℝ) at hbad
    change ε / 2 < leafClockError t.increments
    linarith
  have ho : Tendsto (fun k => ENNReal.ofReal
      ((leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < leafClockDeviation (toPlaneTree τ) (q k)})) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  apply ho.congr'
  filter_upwards [] with k
  change ENNReal.ofReal (((leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)
    {τ | ε < leafClockDeviation (toPlaneTree τ) (q k)}).toReal) = _
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

end

end StableLaminations.Proofs.Numbered.Theorem3_3I

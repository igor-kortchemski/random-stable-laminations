module

public import StableLaminations.DefsAux
public import BGW.StableTrees.RecordRangeDimension
public import BGW.Geometry.Dimension.CoveringBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Proof of `StableLaminations.proposition_5_3`

The library record-range estimates are converted to upper Minkowski dimension bounds through
the external covering numbers used in the definition of `upperMinkowskiDim`.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition5_3

/-- A finite covering exponent gives convergence to zero at every strictly larger exponent. -/
private theorem tendsto_coveringNumber_mul_rpow {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {c : ℝ≥0∞} {d s : ℝ} (hA : Metric.HasCoveringExponent A c d)
    (hc : c ≠ ∞) (hd : 0 ≤ d) (hds : d < s) :
    Tendsto (fun ε : ℝ≥0 =>
      ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ s)
      (𝓝[>] 0) (𝓝 0) := by
  have hs : 0 < s := hd.trans_lt hds
  have hcoe : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    (ENNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  by_cases hdiam : Metric.ediam A = 0
  · have hpow : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) ^ s) (𝓝[>] 0) (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := s)).tendsto (0 : ℝ≥0∞)).comp hcoe
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hs] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [] with ε
    calc
      ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ s
          ≤ 1 * (ε : ℝ≥0∞) ^ s := by
            gcongr
            exact_mod_cast Metric.externalCoveringNumber_le_one_of_ediam_le
              (A := A) (ε := ε) (by simp [hdiam])
      _ = (ε : ℝ≥0∞) ^ s := one_mul _
  · have hsmall : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (ε : ℝ≥0∞) ≤ Metric.ediam A := by
      apply hcoe.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hdiam)) |>.mono
      exact fun _ h => h.le
    have hpos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have hbound : Tendsto (fun ε : ℝ≥0 => c * (ε : ℝ≥0∞) ^ (s - d))
        (𝓝[>] 0) (𝓝 0) := by
      have h := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hc (sub_pos.mpr hds)).comp hcoe
      exact h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hsmall, hpos] with ε hεdiam hε
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hε).ne'
    calc
      ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ s
          ≤ (c * (ε : ℝ≥0∞)⁻¹ ^ d) * (ε : ℝ≥0∞) ^ s := by
            gcongr
            exact (ENat.toENNReal_le.mpr (Metric.externalCoveringNumber_le_coveringNumber ε A)).trans
              (hA.coveringNumber_le ε hεdiam)
      _ = c * (ε : ℝ≥0∞) ^ (s - d) := by
        rw [mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          ← ENNReal.rpow_add (-d) s hε0 (by simp)]
        congr 2
        ring

/-- The covering cost of minimal internal covers at radius `2ε` is controlled by the external
covering cost at radius `ε`. -/
private theorem minimalCover_cost_le_external {X : Type*} [EMetricSpace X]
    {A : Set X} {d : ℝ≥0} {ε : ℝ≥0}
    (hN : Metric.externalCoveringNumber ε A ≠ ⊤) :
    ∑ x ∈ (Metric.finite_minimalCover (ε := 2 * ε) (A := A)).toFinset,
      Metric.ediam (Metric.closedEBall x ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ) ≤
        4 ^ (d : ℝ) * (ENat.toENNReal (Metric.externalCoveringNumber ε A) *
          (ε : ℝ≥0∞) ^ (d : ℝ)) := by
  classical
  have hN' : Metric.coveringNumber (2 * ε) A ≠ ⊤ :=
    ne_top_of_le_ne_top hN (Metric.coveringNumber_two_mul_le_externalCoveringNumber ε A)
  have hcard :
      ((Metric.finite_minimalCover (ε := 2 * ε) (A := A)).toFinset.card : ℝ≥0∞) =
        (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) := by
    norm_cast
    rw [← (Metric.finite_minimalCover (ε := 2 * ε) (A := A)).encard_eq_coe_toFinset_card,
      Metric.encard_minimalCover hN']
  calc
    ∑ x ∈ (Metric.finite_minimalCover (ε := 2 * ε) (A := A)).toFinset,
        Metric.ediam (Metric.closedEBall x ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ)
      ≤ ∑ _x ∈ (Metric.finite_minimalCover (ε := 2 * ε) (A := A)).toFinset,
          (2 * ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ) := by
        gcongr with x hx
        exact Metric.ediam_closedEBall_le
    _ = (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) *
          (2 * ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ENat.toENNReal (Metric.externalCoveringNumber ε A) *
          (2 * ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ) := by
        gcongr
        exact Metric.coveringNumber_two_mul_le_externalCoveringNumber ε A
    _ = 4 ^ (d : ℝ) * (ENat.toENNReal (Metric.externalCoveringNumber ε A) *
          (ε : ℝ≥0∞) ^ (d : ℝ)) := by
        rw [show (2 * ((2 * ε : ℝ≥0) : ℝ≥0∞)) = 4 * (ε : ℝ≥0∞) by
          simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]
          ring]
        rw [ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg]
        ring

/-- Vanishing external covering cost at a nonnegative exponent bounds Hausdorff dimension. -/
private theorem dimH_le_of_tendsto_externalCovering {X : Type*} [MetricSpace X]
    (A : Set X) (d : ℝ≥0)
    (h : Tendsto (fun ε : ℝ≥0 =>
      ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ (d : ℝ))
      (𝓝[>] 0) (𝓝 0)) :
    dimH A ≤ (d : ℝ≥0∞) := by
  classical
  let C : ℝ≥0 → Finset X := fun ε =>
    (Metric.finite_minimalCover (ε := 2 * ε) (A := A)).toFinset
  have hcoe : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    (ENNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hfin : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, Metric.externalCoveringNumber ε A ≠ ⊤ := by
    filter_upwards [h.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞)), hpos] with ε hε hεpos
    intro hN
    have hpow : (ε : ℝ≥0∞) ^ (d : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast hεpos) (by simp)).ne'
    simp [hN, hpow] at hε
  apply BGW.Geometry.Dimension.dimH_le_of_finite_covering_liminf_ne_top
    (ι := fun ε => C ε) (d := d) (l := 𝓝[>] (0 : ℝ≥0)) (r := fun ε => 4 * (ε : ℝ≥0∞))
    (t := fun ε (x : C ε) => Metric.closedEBall (x : X) ((2 * ε : ℝ≥0) : ℝ≥0∞))
  · simpa using ENNReal.Tendsto.const_mul hcoe
      (Or.inr (by finiteness : (4 : ℝ≥0∞) ≠ ∞))
  · filter_upwards [] with ε x
    simpa [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc] using
      (Metric.ediam_closedEBall_le (x := (x : X)) (r := ((2 * ε : ℝ≥0) : ℝ≥0∞)))
  · filter_upwards [hfin] with ε hN
    have hN' : Metric.coveringNumber (2 * ε) A ≠ ⊤ :=
      ne_top_of_le_ne_top hN (Metric.coveringNumber_two_mul_le_externalCoveringNumber ε A)
    have hcover := Metric.isCover_minimalCover (ε := 2 * ε) (A := A) hN'
    rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hcover
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hcover hz)
    refine Set.mem_iUnion.mpr ⟨⟨y, ?_⟩, ?_⟩
    · simpa only [C, Set.Finite.mem_toFinset] using hy
    · exact hzy
  · have hcost : Tendsto (fun ε : ℝ≥0 => ∑ x : C ε,
        Metric.ediam (Metric.closedEBall (x : X) ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have hmajor : Tendsto (fun ε : ℝ≥0 => 4 ^ (d : ℝ) *
          (ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ (d : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul h (Or.inr (by finiteness : (4 : ℝ≥0∞) ^ (d : ℝ) ≠ ∞))
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
        (Eventually.of_forall fun _ => zero_le)
      filter_upwards [hfin] with ε hN
      rw [(C ε).sum_coe_sort (fun x =>
        Metric.ediam (Metric.closedEBall x ((2 * ε : ℝ≥0) : ℝ≥0∞)) ^ (d : ℝ))]
      exact minimalCover_cost_le_external hN
    rw [hcost.liminf_eq]
    exact bot_ne_top

/-- Hausdorff dimension is bounded by the upper Minkowski dimension defined by external covers. -/
theorem dimH_le_upperMinkowskiDim {X : Type*} [MetricSpace X] (A : Set X) :
    dimH A ≤ StableLaminations.upperMinkowskiDim A := by
  unfold StableLaminations.upperMinkowskiDim
  refine le_iInf fun d => le_iInf fun hd => ?_
  exact dimH_le_of_tendsto_externalCovering A d hd

/-- Covering exponents at every exponent strictly above `d` give the upper Minkowski bound `d`. -/
theorem upperMinkowskiDim_le_of_hasCoveringExponent {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ d' : ℝ, d < d' → ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent A c d') :
    StableLaminations.upperMinkowskiDim A ≤ ENNReal.ofReal d := by
  let dn : ℝ≥0 := ⟨d, hd⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  change StableLaminations.upperMinkowskiDim A ≤ (dn : ℝ≥0∞)
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  by_cases hbtop : b = ∞
  · simp [hbtop]
  lift b to ℝ≥0 using hbtop
  have hdb : dn < b := by exact_mod_cast hb
  let s : ℝ≥0 := (dn + b) / 2
  have hds : dn < s := left_lt_add_div_two.mpr hdb
  have hsb : s ≤ b := (add_div_two_lt_right.mpr hdb).le
  have hds' : d < (dn + (s : ℝ)) / 2 := by
    change d < (d + (s : ℝ)) / 2
    have : d < (s : ℝ) := by exact_mod_cast hds
    linarith
  obtain ⟨c, hc, hA⟩ := h ((d + (s : ℝ)) / 2) hds'
  have ht : Tendsto (fun ε : ℝ≥0 =>
      ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ (s : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_coveringNumber_mul_rpow hA hc (by positivity) ?_
    have : d < (s : ℝ) := by exact_mod_cast hds
    linarith
  calc
    StableLaminations.upperMinkowskiDim A ≤ (s : ℝ≥0∞) := by
      unfold StableLaminations.upperMinkowskiDim
      exact iInf_le_of_le s (iInf_le_of_le ht le_rfl)
    _ ≤ (b : ℝ≥0∞) := by exact_mod_cast hsb

/-- Identify both dimensions from Hausdorff dimension and finite covering coefficients at every
strictly larger exponent. -/
theorem dimensions_eq_of_hasCoveringExponent {X : Type*} [MetricSpace X]
    {A : Set X} {d : ℝ} (hd : 0 ≤ d) (hDim : dimH A = ENNReal.ofReal d)
    (hCover : ∀ d' : ℝ, d < d' →
      ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent A c d') :
    dimH A = ENNReal.ofReal d ∧ StableLaminations.upperMinkowskiDim A = ENNReal.ofReal d := by
  refine ⟨hDim, le_antisymm (upperMinkowskiDim_le_of_hasCoveringExponent hd hCover) ?_⟩
  rw [← hDim]
  exact dimH_le_upperMinkowskiDim A

/-- **Proposition 5.3.** Dimensions of the running-supremum and running-infimum record sets. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      let A : Set ℝ := (fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ supRunning f s = f.1 s}
      let A' : Set ℝ := (fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ runningInfLoc f s = f.1 s}
      dimH A = ENNReal.ofReal (1 - 1 / θ) ∧ upperMinkowskiDim A = ENNReal.ofReal (1 - 1 / θ) ∧
        dimH A' = ENNReal.ofReal (1 / θ) ∧ upperMinkowskiDim A' = ENNReal.ofReal (1 / θ) := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hrecip : 0 < 1 / θ := one_div_pos.mpr hθ0
  have hrecip_lt : 1 / θ < 1 := (div_lt_iff₀ hθ0).mpr (by simpa using hθ.1)
  filter_upwards [ae_stableSupRecordRange_dimH hθ', ae_stableInfRecordRange_dimH hθ',
    ae_stableSupRecordRange_coveringExponent hθ', ae_stableInfRecordRange_coveringExponent hθ']
    with f hsupDim hinfDim hsupCover hinfCover t ht
  dsimp only
  have hsup := dimensions_eq_of_hasCoveringExponent (sub_nonneg.mpr hrecip_lt.le)
    (by simpa only [stableSupRecordSet] using hsupDim t ht)
    (by simpa only [stableSupRecordSet] using hsupCover t ht)
  have hinf := dimensions_eq_of_hasCoveringExponent hrecip.le
    (by simpa only [stableInfRecordSet] using hinfDim t ht)
    (by simpa only [stableInfRecordSet] using hinfCover t ht)
  exact ⟨hsup.1, hsup.2, hinf.1, hinf.2⟩

end StableLaminations.Proofs.Numbered.Proposition5_3

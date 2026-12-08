module

public import StableLaminations.DefsAux
public import BGW.Laminations.ConditionedDissection
public import BGW.Laminations.DecoratedFaces
public import BGW.Laminations.CadlagApproximationAux
public import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock
public import StableLaminations.Proofs.Numbered.Theorem3_3I
public import BGW.StableTrees.UnitExcursionDensity
public import BGW.StableTrees.UnitExcursionDensityTransfer
public import BGW.StableTrees.StableExcursionPathRegularity
public import BGW.ContinuumTrees.BrownianBridge
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.Laminations.ConditionedDissectionBrownianAux
public import BGW.Skorokhod.Measurable

/-!
# Proof of `StableLaminations.lemma_3_6`

Jump matching at a first-return chord gives a positive discrete jump near its initial time. A
low point after the return proves the first window inequality; the J1 time change and the strict
minimum before the return prove the second one. This is the window form of Lemma 3.6.

The coupling of Section 3.2 only prescribes the law of `X`. Since `levyExcLaw θ` is not a Dirac
mass (`levyExcLaw_ne_dirac`), the equality `Measure.map X P = levyExcLaw θ` forces `X` to be
almost everywhere measurable (`aemeasurable_of_map_eq_levyExcLaw`).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Lemma3_6

open BGW.Laminations.SimplyGeneratedNoncrossingPartition (tree_length_pos gridTime stepPath_jump_grid)

noncomputable section

/-! ### The normalized excursion law is not a Dirac mass -/

/-- An almost-sure property under a Dirac mass holds at its atom (no measurability needed). -/
theorem of_ae_dirac {α : Type*} [MeasurableSpace α] {z : α} {p : α → Prop}
    (h : ∀ᵐ x ∂(Measure.dirac z), p x) : p z := by
  by_contra hz
  have h0 : Measure.dirac z {x | ¬ p x} = 0 := ae_iff.mp h
  rw [Measure.dirac_apply_of_mem (show z ∈ {x | ¬ p x} from hz)] at h0
  exact one_ne_zero h0

/-- For `1 < θ < 2`: a fixed path has a jump at an interior time, while the excursion has no
jump at any fixed interior time almost surely. -/
private theorem levyExcLaw_ne_dirac_of_lt_two {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (z : D 1 ℝ) :
    (levyExcLaw θ : Measure (D 1 ℝ)) ≠ Measure.dirac z := by
  intro h
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hdense : DenseJumpTimes z := by
    have hae := ae_denseJumpTimes_levyExcLaw hθ
    rw [h] at hae
    exact of_ae_dirac hae
  have hne : (Set.Ioo (0 : unitInterval) 1).Nonempty :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, show (0 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) < 1 by norm_num⟩
  obtain ⟨s, hsI, hs⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hne
  let a : ℝ≥0 := ⟨(s : ℝ), s.2.1⟩
  have ha : a ∈ Set.Ioo (0 : ℝ≥0) 1 :=
    ⟨show (0 : ℝ) < s from hsI.1, show (s : ℝ) < 1 from hsI.2⟩
  have hl : ∀ᵐ f : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), Function.leftLim f s = f s := by
    change ∀ᵐ f ∂((unitExcursionLaw θ : Measure Excursion).map (excursionRestrict 1)), _
    apply (ae_map_iff (measurable_excursionRestrict 1).aemeasurable
      (measurableSet_eq_fun (Skorokhod.measurable_leftLim_eval s)
        (Skorokhod.measurable_eval s))).mpr
    filter_upwards [levyExcLaw_noFixedJump hθ' a ha] with e he
    erw [leftLim_excursionRestrict 1 a ha.1 ha.2.le]
    exact he
  rw [h] at hl
  exact hs (sub_eq_zero.mpr (of_ae_dirac hl).symm)

/-- The values of a continuous loop above its starting value are bounded by the supremum of its
Vervaat transform. -/
private theorem sub_le_of_vervaat_le {b : C(unitInterval, ℝ)} (hloop : b 0 = b 1) {C : ℝ}
    (hC : ∀ t, BGW.ContinuumTrees.Vervaat.vervaat ⟨b, hloop⟩ t ≤ C) (s : unitInterval)
    (hs : (s : ℝ) < 1) : b s - b 0 ≤ C := by
  let r := BGW.ContinuumTrees.Vervaat.firstMinimum b
  let t : unitInterval := ⟨Int.fract ((s : ℝ) - r), unitInterval.fract_mem _⟩
  have hshift : BGW.ContinuumTrees.Coding.circularShift r t = s := by
    apply Subtype.ext
    change Int.fract ((r : ℝ) + Int.fract ((s : ℝ) - r)) = s
    have hsum : (r : ℝ) + Int.fract ((s : ℝ) - r) = (s : ℝ) - (⌊(s : ℝ) - r⌋ : ℤ) := by
      rw [← Int.self_sub_floor]
      ring
    rw [hsum, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨s.2.1, hs⟩]
  have h1 : b (BGW.ContinuumTrees.Coding.circularShift r t) -
      BGW.ContinuumTrees.Coding.intervalMin b 0 1 ≤ C := hC t
  rw [hshift] at h1
  have hm : BGW.ContinuumTrees.Coding.intervalMin b 0 1 ≤ b 0 :=
    BGW.ContinuumTrees.Coding.intervalMin_le b 0 1 Set.left_mem_uIcc
  linarith

/-- For `θ = 2`: a Dirac excursion law would bound the Brownian bridge at time `1/2`, whose law
is a nondegenerate Gaussian. -/
private theorem levyExcLaw_two_ne_dirac (z : D 1 ℝ) :
    (levyExcLaw 2 : Measure (D 1 ℝ)) ≠ Measure.dirac z := by
  intro h
  obtain ⟨g, hg, hglaw, -⟩ := ConditionedDissection.exists_brownian_path_section
  rw [h, Measure.map_dirac' hg] at hglaw
  let C : ℝ := ‖g z‖
  let A : Set C(unitInterval, ℝ) := {f | ∀ t, f t ≤ C}
  have hA : MeasurableSet A := by
    have hc : IsClosed A := by
      simp only [A, Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t) continuous_const
    exact hc.measurableSet
  have hlaw : ∀ᵐ f ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)),
      f ∈ A := by
    rw [← hglaw]
    exact (ae_dirac_iff (p := fun f => f ∈ A) hA).mpr
      fun t => (Real.le_norm_self _).trans ((g z).norm_coe_le_norm t)
  rw [BGW.ContinuumTrees.VervaatBridge.coe_law] at hlaw
  have hpath := (ae_map_iff BGW.ContinuumTrees.VervaatBridge.measurable_path.aemeasurable
    (p := fun f => f ∈ A) hA).mp hlaw
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Y : (ℝ≥0 → ℝ) → ℝ := fun ω => BGW.ContinuumTrees.BrownianBridge.path ω half
  have hYm : Measurable Y :=
    (continuous_eval_const half).measurable.comp BGW.ContinuumTrees.BrownianBridge.measurable_path
  have hle : ∀ᵐ ω ∂ProbabilityTheory.gaussianLimit, Y ω ≤ C := by
    filter_upwards [hpath] with ω hω
    have hb := sub_le_of_vervaat_le ((BGW.ContinuumTrees.BrownianBridge.path_zero ω).trans
      (BGW.ContinuumTrees.BrownianBridge.path_one ω).symm) hω half
      (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [BGW.ContinuumTrees.BrownianBridge.path_zero, sub_zero] at hb
    exact hb
  have hgauss : ProbabilityTheory.HasGaussianLaw Y ProbabilityTheory.gaussianLimit :=
    BGW.ContinuumTrees.BrownianBridge.isGaussianProcess_path.hasGaussianLaw_eval half
  have hvar : ProbabilityTheory.variance Y ProbabilityTheory.gaussianLimit = 1 / 4 := by
    rw [← ProbabilityTheory.covariance_self hYm.aemeasurable]
    have hcov := BGW.ContinuumTrees.BrownianBridge.covariance_path half half
    rw [min_self] at hcov
    rw [hcov]
    norm_num [half]
  have hmap := hgauss.map_eq_gaussianReal
  rw [hvar] at hmap
  have hv : (1 / 4 : ℝ).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero]
    norm_num
  have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous'
    (∫ ω, Y ω ∂ProbabilityTheory.gaussianLimit) hv
  have hzero : (ProbabilityTheory.gaussianLimit.map Y) (Set.Ioi C) = 0 := by
    rw [Measure.map_apply hYm measurableSet_Ioi]
    have h0 := ae_iff.mp hle
    have hset : Y ⁻¹' Set.Ioi C = {ω | ¬ Y ω ≤ C} := by
      ext ω
      simp
    rw [hset]
    exact h0
  rw [hmap] at hzero
  have hvol := hac hzero
  rw [Real.volume_Ioi] at hvol
  exact ENNReal.top_ne_zero hvol

/-- The normalized excursion law `P^exc` is not a Dirac mass. -/
theorem levyExcLaw_ne_dirac {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (z : D 1 ℝ) :
    (levyExcLaw θ : Measure (D 1 ℝ)) ≠ Measure.dirac z := by
  rcases hθ.2.lt_or_eq with hlt | rfl
  · exact levyExcLaw_ne_dirac_of_lt_two ⟨hθ.1, hlt⟩ z
  · exact levyExcLaw_two_ne_dirac z

/-- A random path with law `P^exc` is almost everywhere measurable: otherwise its image measure
would be a Dirac mass. -/
theorem aemeasurable_of_map_eq_levyExcLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {X : Ω → D 1 ℝ}
    (h : Measure.map X P = (levyExcLaw θ : Measure (D 1 ℝ))) : AEMeasurable X P := by
  by_contra hm
  exact levyExcLaw_ne_dirac hθ _
    (h.symm.trans (Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero P)))

/-! ### Lemma 3.6 -/

/-- The supplied denominator controls the true leaf clock even without an almost-sure
leaf-count statement. The full-prefix ratio is close to one, and each prefix contributes at most
the same relative denominator error. -/
private theorem leafClockError_le_two_deviation_aux (t : PlaneTree) (q : ℕ) :
    leafClockError t.increments ≤ 2 * leafClockDeviation t ((q : ℝ) + 1) +
      1 / ((q : ℝ) + 1) := by
  let l := t.degrees.count 0
  let D := leafClockDeviation t ((q : ℝ) + 1)
  let C : ℝ := (q : ℝ) + 1
  let A : ℝ := (l : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hcount (s : unitInterval) :
      (t.degrees.take ⌊(t.size : ℝ) * (s : ℝ)⌋₊).count 0 ≤ l := by
    dsimp [l]
    exact (List.take_sublist _ t.degrees).count_le 0
  have hdev (s : unitInterval) :
      |(((t.degrees.take ⌊(t.size : ℝ) * (s : ℝ)⌋₊).count 0 : ℕ) : ℝ) / C - (s : ℝ)| ≤ D := by
    apply le_ciSup _ s
    refine ⟨((l : ℝ) / C) + 1, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hle := hcount u
    have hleR : (((t.degrees.take ⌊(t.size : ℝ) * (u : ℝ)⌋₊).count 0 : ℕ) : ℝ) ≤ l := by
      exact_mod_cast hle
    have hn : 0 ≤ (((t.degrees.take ⌊(t.size : ℝ) * (u : ℝ)⌋₊).count 0 : ℕ) : ℝ) / C :=
      div_nonneg (Nat.cast_nonneg _) hC.le
    have hu0 := u.property.1
    have hu1 := u.property.2
    rw [abs_le]
    constructor
    · have hR0 : 0 ≤ (l : ℝ) / C := div_nonneg (Nat.cast_nonneg _) hC.le
      change -(((l : ℝ) / C) + 1) ≤
        (((t.degrees.take ⌊(t.size : ℝ) * (u : ℝ)⌋₊).count 0 : ℕ) : ℝ) / C - (u : ℝ)
      linarith
    · change (((t.degrees.take ⌊(t.size : ℝ) * (u : ℝ)⌋₊).count 0 : ℕ) : ℝ) / C -
          (u : ℝ) ≤ ((l : ℝ) / C) + 1
      have hdiv : (((t.degrees.take ⌊(t.size : ℝ) * (u : ℝ)⌋₊).count 0 : ℕ) : ℝ) / C ≤
          (l : ℝ) / C := (div_le_div_iff_of_pos_right hC).mpr hleR
      linarith
  have hratio : |(l : ℝ) / C - 1| ≤ D := by
    have h := hdev 1
    have htake : t.degrees.take ⌊(t.size : ℝ) * ((1 : unitInterval) : ℝ)⌋₊ = t.degrees := by
      simp [← PlaneTree.length_degrees]
    rw [htake] at h
    simpa using h
  apply ciSup_le
  intro s
  let M := (t.degrees.take ⌊(t.size : ℝ) * (s : ℝ)⌋₊).count 0
  have hMl : M ≤ l := hcount s
  have hMlR : (M : ℝ) ≤ l := by exact_mod_cast hMl
  have hMA : (M : ℝ) / A ≤ 1 := (div_le_one hA).mpr (by dsimp [A]; linarith)
  have hMA0 : 0 ≤ (M : ℝ) / A := div_nonneg (Nat.cast_nonneg _) hA.le
  have htime : (excursionLeafTime t.increments ⌊(t.size : ℝ) * (s : ℝ)⌋₊ : ℝ) =
      (M : ℝ) / A := by
    rw [coe_excursionLeafTime, excursionLeafCount, Theorem3_3I.count_take_increments,
      Theorem3_3I.count_increments]
  rw [PlaneTree.length_increments, htime]
  have hmain : |(M : ℝ) / C - (s : ℝ)| ≤ D := by
    simpa only [M] using hdev s
  have hratio' : |((q : ℝ) - (l : ℝ)) / C| ≤ D + 1 / C := by
    have heq : ((q : ℝ) - (l : ℝ)) / C = -(((l : ℝ) / C - 1) + 1 / C) := by
      dsimp [C]
      field_simp
      ring
    rw [heq, abs_neg]
    calc
      |((l : ℝ) / C - 1) + 1 / C| ≤ |(l : ℝ) / C - 1| + |1 / C| := abs_add_le _ _
      _ = |(l : ℝ) / C - 1| + 1 / C := by rw [abs_of_nonneg (by positivity : 0 ≤ 1 / C)]
      _ ≤ D + 1 / C := add_le_add hratio le_rfl
  have hrewrite : (M : ℝ) / A - (M : ℝ) / C =
      (((q : ℝ) - (l : ℝ)) / C) * ((M : ℝ) / A) := by
    dsimp [A, C]
    field_simp
    ring
  have hden : |(M : ℝ) / A - (M : ℝ) / C| ≤ D + 1 / C := by
    rw [hrewrite, abs_mul, abs_of_nonneg hMA0]
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hratio
    calc
      |((q : ℝ) - (l : ℝ)) / C| * ((M : ℝ) / A) ≤ (D + 1 / C) * 1 :=
        mul_le_mul hratio' hMA (by positivity) (add_nonneg hD0 (by positivity))
      _ = D + 1 / C := mul_one _
  calc
    |(M : ℝ) / A - (s : ℝ)| ≤ |(M : ℝ) / C - (s : ℝ)| +
        |(M : ℝ) / A - (M : ℝ) / C| := by
      have h := abs_sub_le ((M : ℝ) / A) ((M : ℝ) / C) (s : ℝ)
      have h' := abs_sub_le ((M : ℝ) / C) (s : ℝ) ((M : ℝ) / A)
      rw [abs_sub_comm ((M : ℝ) / C) ((M : ℝ) / A)] at h'
      linarith
    _ ≤ D + (D + 1 / C) := add_le_add hmain hden
    _ = 2 * leafClockDeviation t ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) := by
      dsimp [D, C]
      ring

/-- The coupling's deviation convention becomes the library's uniform leaf clock. -/
theorem uniformLeafClock_of_leafDeviation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → PlaneTree} {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop)
    (hdev : ∀ᵐ ω ∂P, Tendsto
      (fun n => leafClockDeviation (T n ω) ((q n : ℝ) + 1)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, UniformLeafClock (fun n => (T n ω).increments) := by
  have hqR : Tendsto (fun n => (q n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hq)
  have hinv : Tendsto (fun n => 1 / ((q n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  filter_upwards [hdev] with ω hω
  rw [uniformLeafClock_iff_tendsto_leafClockError]
  apply squeeze_zero (fun n => leafClockError_nonneg _)
    (fun n => leafClockError_le_two_deviation_aux (T n ω) (q n))
  simpa only [Nat.cast_add, Nat.cast_one, add_comm, add_zero, mul_zero] using
    (hω.const_mul 2).add hinv

/-- Deterministic window inequalities at a jump-generated first-return chord. -/
private theorem eventually_jump_window (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {s t : unitInterval} (hs : 0 < pathJump Z s) (hfr : IsFirstReturn Z s t)
    {ε : ℝ} (hε : 0 < ε) (hεst : ε < ((t : ℝ) - s) / 2)
    (hε1 : ε < (1 - (t : ℝ)) / 2) :
    ∀ᶠ n in atTop, ∃ sn : unitInterval,
      (s : ℝ) - ε < sn ∧ (sn : ℝ) < s + ε ∧
      (∃ m : ℕ, (sn : ℝ) = m / (x n).length) ∧
      cadlagWindowInf (stepPath (x n) (B n)) (t - ε) (t + ε) <
        Function.leftLim (stepPath (x n) (B n)) sn ∧
      Function.leftLim (stepPath (x n) (B n)) sn <
        cadlagWindowInf (stepPath (x n) (B n)) sn (t - ε) := by
  obtain ⟨hst, ht, hbar⟩ := (isFirstReturn_iff Z hjump).mp hfr
  obtain ⟨z, hz, hZz⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore
    (pos_of_pathJump_pos Z hs) (hst.trans_le le_top) hs
  have ht1 : t < 1 := by
    by_contra! h
    have heq : t = 1 := top_unique h
    rw [heq, hZ1] at ht
    linarith [hZpos z hz.1 (hz.2.trans (hst.trans_le le_top))]
  have hstR : (s : ℝ) < t := hst
  have ht1R : (t : ℝ) < 1 := ht1
  let a : unitInterval := ⟨(t : ℝ) - ε, ⟨by linarith [s.property.1], by linarith⟩⟩
  let b : unitInterval := ⟨(t : ℝ) + ε, ⟨by linarith [t.property.1], by linarith⟩⟩
  have hsa : s < a := show (s : ℝ) < (t : ℝ) - ε by linarith
  have hat : a < t := sub_lt_self _ hε
  have htb : t < b := lt_add_of_pos_right _ hε
  obtain ⟨r, hr, hZr⟩ := exists_lt_value_after_jump_return Z hbefore hlocal hst htb hs ht
    (fun y hy => ht.trans_le (hbar y hy).le)
  let c : unitInterval := ⟨((t : ℝ) - ε + t) / 2,
    ⟨by dsimp [a] at *; linarith [s.property.1], by dsimp [a] at *; linarith⟩⟩
  have hac : a < c := by
    change (a : ℝ) < (c : ℝ)
    dsimp [a, c]
    linarith
  have hct : c < t := by
    change (c : ℝ) < (t : ℝ)
    dsimp [a, c]
    linarith
  have hsc : s < c := hsa.trans hac
  let M := cadlagWindowInf Z s c
  obtain ⟨p, hp, hZp⟩ := exists_eq_cadlagWindowInf Z hZ1 hZpos hjump hbefore
    (a := (s : ℝ)) (b := (c : ℝ)) ⟨s, le_rfl, hsc.le⟩
  have hM : Function.leftLim Z s < M := by
    change Function.leftLim Z s < cadlagWindowInf Z s c
    rw [← hZp]
    rcases (show s ≤ p from hp.1).lt_or_eq with hsp | rfl
    · exact hbar p ⟨hsp, hp.2.trans_lt hct⟩
    · exact sub_pos.mp hs
  let η := min (ε / 4) ((min ((a : ℝ) - s) (min ((c : ℝ) - a) (min ((r : ℝ) - a)
    (min ((b : ℝ) - r) (min (M - Function.leftLim Z s) (Z t - Z r)))))) / 3)
  have has : 0 < (a : ℝ) - s := sub_pos.mpr hsa
  have hca : 0 < (c : ℝ) - a := sub_pos.mpr hac
  have hra : 0 < (r : ℝ) - a := sub_pos.mpr (hat.trans hr.1)
  have hbr : 0 < (b : ℝ) - r := sub_pos.mpr hr.2
  have hgap : 0 < min ((a : ℝ) - s) (min ((c : ℝ) - a) (min ((r : ℝ) - a)
      (min ((b : ℝ) - r) (min (M - Function.leftLim Z s) (Z t - Z r))))) :=
    lt_min has (lt_min hca (lt_min hra (lt_min hbr
      (lt_min (sub_pos.mpr hM) (sub_pos.mpr hZr)))))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηinner : η ≤ (min ((a : ℝ) - s) (min ((c : ℝ) - a) (min ((r : ℝ) - a)
      (min ((b : ℝ) - r) (min (M - Function.leftLim Z s) (Z t - Z r)))))) / 3 :=
    min_le_right _ _
  have hηas : η ≤ (a : ℝ) - s := by
    have hi := hηinner.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    linarith
  have hηca : η ≤ (c : ℝ) - a := by
    have hi := hηinner.trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
    linarith
  have hηra : η ≤ (r : ℝ) - a := by
    have hi := hηinner.trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num))
    linarith
  have hηbr : η ≤ (b : ℝ) - r := by
    have hi := hηinner.trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) (by norm_num))
    linarith
  have hηM : η ≤ (M - Function.leftLim Z s) / 3 := by
    apply hηinner.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηr : η ≤ (Z t - Z r) / 3 := by
    apply hηinner.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have hmatch := (finite_jump_matching hσ {s} (by simpa using hs.ne')).2.1 s (by simp)
  have hpre := Metric.tendsto_nhds.mp hmatch.2.2.1 η hη
  have hjump' := hmatch.2.2.2.eventually (eventually_gt_nhds hs)
  filter_upwards [eventually_jumpAligned_close hσ hη, hpre, hjump'] with n hn hpreₙ hj
  let w := x n
  let Xn := stepPath w (B n)
  have hw := tree_length_pos (hx n)
  obtain ⟨l, hl, hls, hWl, _⟩ := stepPath_jump_grid w (B n) (hB n) hw hj
  let sn := σ n s
  let j := ⌊(w.length : ℝ) * (σ n r : ℝ)⌋₊
  have hdrop : ((w.take j).sum : ℝ) / B n < ((w.take l).sum : ℝ) / B n := by
    rw [hWl, Real.dist_eq] at hpreₙ
    have hrₙ := (abs_lt.mp (hn r).2).2
    change (↑(w.take j).sum : ℝ) / B n - Z r < η at hrₙ
    have hh := (abs_lt.mp hpreₙ).1
    have hdrop' : ((w.take j).sum : ℝ) / B n < Function.leftLim Z s - 2 * η := by
      rw [← ht]
      linarith
    linarith
  have hleft : Function.leftLim Xn sn = ((w.take l).sum : ℝ) / B n := by
    change Function.leftLim (stepPath w (B n)) sn = ((w.take l).sum : ℝ) / B n
    exact hWl
  have hsnear : |(sn : ℝ) - (s : ℝ)| < η := by
    exact (hn s).1
  have hsn_a : sn < a := by
    change (sn : ℝ) < (a : ℝ)
    have hsTime := abs_lt.mp hsnear
    dsimp [a]
    linarith
  have hrtime : (σ n r : ℝ) ∈ Set.Icc ((t : ℝ) - ε) ((t : ℝ) + ε) := by
    have hclock := abs_lt.mp (hn r).1
    dsimp [a, b] at hr hra hbr hηra hηbr ⊢
    constructor <;> linarith
  have hvalue : Xn (σ n r) < Function.leftLim Xn sn := by
    rw [hleft]
    change ((w.take j).sum : ℝ) / B n < ((w.take l).sum : ℝ) / B n
    exact hdrop
  have hfirst : cadlagWindowInf Xn (t - ε) (t + ε) < Function.leftLim Xn sn :=
    (cadlagWindowInf_le Xn hrtime).trans_lt hvalue
  have hprelt : Function.leftLim Xn sn < Function.leftLim Z s + η := by
    rw [hWl, Real.dist_eq] at hpreₙ
    rw [hleft]
    have hh := (abs_lt.mp hpreₙ).2
    linarith
  have hleftM : Function.leftLim Xn sn < M - 2 * η := by
    have hηpos := hη
    linarith
  have hne : {y : unitInterval | (y : ℝ) ∈ Set.Icc ((sn : ℝ)) ((t : ℝ) - ε)}.Nonempty := by
    refine ⟨sn, ?_⟩
    change (sn : ℝ) ∈ Set.Icc ((sn : ℝ)) ((t : ℝ) - ε)
    exact ⟨le_rfl, hsn_a.le⟩
  have hlower : M - η ≤ cadlagWindowInf Xn sn (t - ε) := by
    apply le_cadlagWindowInf Xn hne
    intro y hy
    let u := (σ n).symm y
    have hsu : s ≤ u := by
      apply ((σ n).le_symm_apply).mpr
      exact hy.1
    have huc : u ≤ c := by
      have htime := abs_lt.mp (hn u).1
      rw [(σ n).apply_symm_apply y] at htime
      change (u : ℝ) ≤ (c : ℝ)
      have hy' : (y : ℝ) ≤ (a : ℝ) := hy.2
      dsimp [a, c] at hca hηca hy' ⊢
      linarith
    have hZu : M ≤ Z u := cadlagWindowInf_le Z ⟨hsu, huc⟩
    have hclose := (abs_lt.mp (hn u).2).1
    rw [(σ n).apply_symm_apply y] at hclose
    dsimp [Xn]
    linarith
  have hsecond : Function.leftLim Xn sn < cadlagWindowInf Xn sn (t - ε) :=
    (hleftM.trans (by linarith)).trans_le hlower
  refine ⟨sn, ?_, ?_, ⟨l + 1, ?_⟩, hfirst, hsecond⟩
  · have hh := abs_lt.mp hsnear
    linarith
  · have hh := abs_lt.mp hsnear
    linarith
  · change (sn : ℝ) = ((l + 1 : ℕ) : ℝ) / w.length
    rw [show sn = gridTime w (l + 1) hl from hls]
    rfl

/-- **Lemma 3.6.** -/
theorem main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, ∀ s : unitInterval, 0 < pathJump (X ω) s →
      let t : unitInterval := sInf {u : unitInterval | s < u ∧ X ω u = Function.leftLim (X ω) s}
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε < ((t : ℝ) - s) / 2 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          let Xn := stepPath (T n ω).increments (B (T n ω).size)
          ∃ sn : unitInterval, (s : ℝ) - ε < sn ∧ (sn : ℝ) < s + ε ∧
            (∃ m : ℕ, (sn : ℝ) = m / (T n ω).size) ∧
            cadlagWindowInf Xn (t - ε) (t + ε) < Function.leftLim Xn sn ∧
            Function.leftLim Xn sn < cadlagWindowInf Xn sn (t - ε) := by
  -- The offspring law, the leaf counts and the growth of the norming sequence are not needed.
  have _ : HTheta μ θ ∧ Tendsto q atTop atTop ∧ (∀ k, LeafAdmissible μ (q k)) ∧
      Tendsto B atTop atTop := ⟨hH, hq, hadm, hBtop⟩
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hX : AEMeasurable X P := aemeasurable_of_map_eq_levyExcLaw hθ' hc.2.1
  have hend := levyExcLaw_endpoints_pos hθ'
  have hjump := ae_leftLim_le_levyExcLaw hθ'
  have hreg := ae_stableLaminationRegularity_levyExcLaw hθ
  rw [← hc.2.1] at hend hjump hreg
  filter_upwards [hc.2.2, ae_of_ae_map hX hend, ae_of_ae_map hX hjump,
    ae_of_ae_map hX hreg] with ω hω he hj hr
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := he
  obtain ⟨_, _, _, hbefore, hlocal⟩ := hr
  intro s hs
  let t₀ := jumpLabelPoint (X ω) s 1
  have hfr : IsFirstReturn (X ω) s t₀ := isFirstReturn_jumpLabelPoint_one (X ω) hZ1 hZpos hs
  have ht : t₀ = sInf {u : unitInterval | s < u ∧ X ω u = Function.leftLim (X ω) s} :=
    jumpLabelPoint_one_eq_sInf (X ω) hZ1 hZpos hj hs
  obtain ⟨hst, htlevel, _⟩ := (isFirstReturn_iff (X ω) hj).mp hfr
  obtain ⟨z, hz, hZz⟩ := exists_lt_leftLim_of_dropsBefore (X ω) hbefore
    (pos_of_pathJump_pos (X ω) hs) (hst.trans_le le_top) hs
  have ht1 : t₀ < 1 := by
    by_contra! h
    have heq : t₀ = 1 := top_unique h
    rw [heq] at htlevel
    have hZ1' : X ω (1 : unitInterval) = 0 := hZ1
    rw [hZ1'] at htlevel
    linarith [hZpos z hz.1 (hz.2.trans (hst.trans_le le_top))]
  have ht1R : (t₀ : ℝ) < 1 := ht1
  rw [← ht]
  refine ⟨(1 - (t₀ : ℝ)) / 2, by linarith, ?_⟩
  intro ε hε hε0 hεst
  have hwin := eventually_jump_window (X ω) (fun n => (T n ω).increments)
    (fun n => B (T n ω).size) (fun n => (T n ω).isTreeExcursion_increments)
    (fun n => hBpos _) hω.2 hZ1 hZpos hj hbefore hlocal hs hfr hε hεst hε0
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hwin
  refine ⟨n₀, fun n hn => ?_⟩
  simpa only [PlaneTree.length_increments] using hn₀ n hn


end

end StableLaminations.Proofs.Numbered.Lemma3_6

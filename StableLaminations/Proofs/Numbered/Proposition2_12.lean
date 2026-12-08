module

public import StableLaminations.DefsAux
public import BGW.Laminations.Cadlag
public import BGW.StableTrees.StableExcursionPathRegularity
public import BGW.StableTrees.UnitExcursionLaw

/-!
# Proof of `StableLaminations.proposition_2_12`

The first-return characterization of an ordered chord, and its formulation using the infimum
of the equality-return times from the paper's Proposition 2.12.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_12

noncomputable section

/-- The first time at or after `u` at which the path is at most `q`. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private noncomputable def firstPassage (Z : D 1 ℝ) (u : unitInterval) (q : ℝ) : unitInterval :=
  sInf {r : unitInterval | u ≤ r ∧ Z r ≤ q}

/-- Every left limit of a path with positive interior values is nonnegative. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem leftLim_nonneg_of_pos (Z : D 1 ℝ)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t) (t : unitInterval) :
    0 ≤ Function.leftLim Z t := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot]
    let _ := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one (α := unitInterval)⟩
    apply ge_of_tendsto ((isCadlag Z).isRightContinuous 0).tendsto
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := unitInterval))] with r hr
    exact (hZpos r hr.1 hr.2).le
  · let _ := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim t)
    filter_upwards [Ioo_mem_nhdsLT (bot_lt_iff_ne_bot.mpr ht)] with r hr
    exact (hZpos r (bot_le.trans_lt hr.1) (hr.2.trans_le le_top)).le

-- Copied from random-trees-lean, BGW/Laminations/Cadlag.lean (private there).
private theorem rightContinuousWithinAt_Ici' (Z : D 1 ℝ) (t : unitInterval) :
    ContinuousWithinAt Z (Ici t) t := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous t,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

/-- The first passage is never before its starting time. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem le_firstPassage (Z : D 1 ℝ) (u : unitInterval) (q : ℝ) :
    u ≤ firstPassage Z u q := by
  exact le_sInf fun _ hr => hr.1

/-- A time in the hitting set is after the first passage. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem firstPassage_le_of_mem {Z : D 1 ℝ} {u r : unitInterval} {q : ℝ}
    (hur : u ≤ r) (hr : Z r ≤ q) : firstPassage Z u q ≤ r := by
  exact sInf_le ⟨hur, hr⟩

/-- Before the first passage, the path is strictly above its level. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem lt_of_lt_firstPassage {Z : D 1 ℝ} {u r : unitInterval} {q : ℝ}
    (hur : u ≤ r) (hr : r < firstPassage Z u q) : q < Z r := by
  exact lt_of_not_ge fun h => (not_le_of_gt hr) (firstPassage_le_of_mem hur h)

/-- Right continuity shows that the value at a nonempty first-passage infimum is at most its
level. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem firstPassage_value_le (Z : D 1 ℝ) (u : unitInterval) (q : ℝ)
    (hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty) :
    Z (firstPassage Z u q) ≤ q := by
  let S := {r : unitInterval | u ≤ r ∧ Z r ≤ q}
  let A := Subtype.val '' S
  have hAne : A.Nonempty := hne.image Subtype.val
  have hAbdd : BddBelow A := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact r.property.1⟩
  have hcoe : ((firstPassage Z u q : unitInterval) : ℝ) = sInf A := by
    exact Set.Icc.coe_sInf zero_le_one hne
  obtain ⟨y, -, hy, hyA⟩ := exists_seq_tendsto_sInf hAne hAbdd
  let v : ℕ → unitInterval := fun n => Classical.choose (hyA n)
  have hvS (n : ℕ) : v n ∈ S := (Classical.choose_spec (hyA n)).1
  have hvy (n : ℕ) : ((v n : unitInterval) : ℝ) = y n :=
    (Classical.choose_spec (hyA n)).2
  have hvlim : Tendsto v atTop (𝓝 (firstPassage Z u q)) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hvy] using (show Tendsto y atTop (𝓝 (firstPassage Z u q : ℝ)) by
      rwa [hcoe])
  have hpv (n : ℕ) : firstPassage Z u q ≤ v n := by
    have hle := (isGLB_csInf hAne hAbdd).1 (hyA n)
    rw [← hcoe, ← hvy n] at hle
    exact_mod_cast hle
  have hvlim' : Tendsto v atTop (𝓝[Ici (firstPassage Z u q)] (firstPassage Z u q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hvlim, Eventually.of_forall hpv⟩
  have hZlim : Tendsto (fun n => Z (v n)) atTop (𝓝 (Z (firstPassage Z u q))) :=
    (rightContinuousWithinAt_Ici' Z (firstPassage Z u q)).tendsto.comp hvlim'
  exact le_of_tendsto hZlim (Eventually.of_forall fun n => (hvS n).2)

/-- With nonnegative jumps, a nonempty first passage attains its level exactly. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem firstPassage_eq (Z : D 1 ℝ) (u : unitInterval) (q : ℝ)
    (hqu : q ≤ Z u) (hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    Z (firstPassage Z u q) = q := by
  apply le_antisymm (firstPassage_value_le Z u q hne)
  by_cases hu : u = firstPassage Z u q
  · rwa [← hu]
  · have hup : u < firstPassage Z u q := lt_of_le_of_ne (le_firstPassage Z u q) hu
    have hleft : q ≤ Function.leftLim Z (firstPassage Z u q) := by
      let _ := nhdsLT_neBot_of_exists_lt ⟨u, hup⟩
      apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim (firstPassage Z u q))
      filter_upwards [Ioo_mem_nhdsLT hup] with r hr
      exact (lt_of_lt_firstPassage hr.1.le hr.2).le
    exact hleft.trans (hjump (firstPassage Z u q))

/-- A positive jump separates its starting time from the first passage to its left limit. -/
-- Copied from random-trees-lean, BGW/Laminations/DecoratedFacesAux.lean (private there).
private theorem firstPassage_strict {Z : D 1 ℝ} {u : unitInterval} {q : ℝ}
    (huq : Z u ≤ q → False) (hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty) :
    u < firstPassage Z u q := by
  refine lt_of_le_of_ne (le_firstPassage Z u q) fun h => huq ?_
  rw [h]
  exact firstPassage_value_le Z u q hne

/-- The equality-return infimum of a first return starting at a positive jump. -/
private theorem eq_sInf_of_firstReturn (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {s t : unitInterval}
    (hs : 0 < pathJump Z s) (hst : IsFirstReturn Z s t) :
    t = sInf {u : unitInterval | s ≤ u ∧ Z u = Function.leftLim Z s} := by
  obtain ⟨hst, ht, hopen⟩ := (isFirstReturn_iff Z hjump).mp hst
  apply le_antisymm
  · apply le_sInf
    intro u hu
    by_contra! hut
    rcases hu.1.eq_or_lt with rfl | hsu
    · have hZu : Z s = Function.leftLim Z s := hu.2
      change 0 < Z s - Function.leftLim Z s at hs
      linarith
    · exact (not_lt_of_ge hu.2.le) (hopen u ⟨hsu, hut⟩)
  · exact sInf_le ⟨hst.le, ht⟩

/-- Proposition 2.12, condition (i): for a coding path, the equality-return infimum is exactly
the first return attached to a positive jump. -/
theorem jumpReturnPairs_iff (Z : D 1 ℝ) (hZ : IsCodingPath Z) {s t : unitInterval} :
    (s, t) ∈ jumpReturnPairs Z ↔ 0 < pathJump Z s ∧ IsFirstReturn Z s t := by
  obtain ⟨hZ0, hZ1, hjump, hZpos⟩ := hZ
  constructor
  · rintro ⟨hst, hs, htinf⟩
    refine ⟨hs, ?_⟩
    have hq : 0 ≤ Function.leftLim Z s := leftLim_nonneg_of_pos Z hZpos s
    have hne : {r : unitInterval | s ≤ r ∧ Z r ≤ Function.leftLim Z s}.Nonempty :=
      ⟨1, le_top, hZ1.le.trans hq⟩
    let p := firstPassage Z s (Function.leftLim Z s)
    have hpval : Z p = Function.leftLim Z s := firstPassage_eq Z s _ (hjump s) hne hjump
    have hsp : s < p := firstPassage_strict (fun h => (not_lt_of_ge h) (by
      change Function.leftLim Z s < Z s
      change 0 < Z s - Function.leftLim Z s at hs
      linarith)) hne
    have hpfr : IsFirstReturn Z s p := (isFirstReturn_iff Z hjump).mpr
      ⟨hsp, hpval, fun r hr => lt_of_lt_firstPassage hr.1.le hr.2⟩
    have hpeq : p = sInf {u : unitInterval | s ≤ u ∧ Z u = Function.leftLim Z s} :=
      eq_sInf_of_firstReturn Z hjump hs hpfr
    have ht_eq : t = p := htinf.trans hpeq.symm
    rwa [ht_eq]
  · rintro ⟨hs, hst⟩
    exact ⟨hst.1, hs, eq_sInf_of_firstReturn Z hjump hs hst⟩

/-- **Proposition 2.12.** -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ α β : unitInterval, α < β → (α, β) ≠ (0, 1) →
      ((α, β) ∈ cadlagChordRelation Z ↔
        Xor (0 < pathJump Z α ∧
              β = sInf {u : unitInterval | α ≤ u ∧ Z u = Function.leftLim Z α})
          (pathJump Z α = 0 ∧ Z α = Z β ∧ ∀ r ∈ Set.Ioo α β, Z α < Z r)) := by
  filter_upwards [levyExcLaw_endpoints_pos ⟨hθ.1, hθ.2.le⟩,
    ae_stableLaminationRegularity_levyExcLaw hθ,
    ae_leftLim_le_levyExcLaw ⟨hθ.1, hθ.2.le⟩] with Z hend hreg hjump
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := hend
  have hZ : IsCodingPath Z := ⟨hZ0, hZ1, hjump, hZpos⟩
  intro α β hαβ _
  have hmem : (α, β) ∈ cadlagChordRelation Z ↔ IsFirstReturn Z α β := by
    constructor
    · rintro (heq | hfr | hfr)
      · exact (hαβ.ne heq).elim
      · exact hfr
      · exact (hαβ.not_gt hfr.1).elim
    · exact fun hfr => Or.inr (Or.inl hfr)
  rw [hmem]
  constructor
  · intro hfr
    obtain ⟨-, hβ, hopen⟩ := (isFirstReturn_iff Z hjump).mp hfr
    by_cases hj : pathJump Z α = 0
    · apply Or.inr
      have hleft : Function.leftLim Z α = Z α := by
        change Z α - Function.leftLim Z α = 0 at hj
        linarith
      refine ⟨⟨hj, ?_, ?_⟩, ?_⟩
      · calc Z α = Function.leftLim Z α := hleft.symm
          _ = Z β := hβ.symm
      · intro r hr
        rw [← hleft]
        exact hopen r hr
      · rintro ⟨hjpos, -⟩
        exact hjpos.ne' hj
    · apply Or.inl
      have hjpos : 0 < pathJump Z α :=
        lt_of_le_of_ne (sub_nonneg.mpr (hjump α)) (Ne.symm hj)
      refine ⟨⟨hjpos, eq_sInf_of_firstReturn Z hjump hjpos hfr⟩, ?_⟩
      rintro ⟨hjzero, -, -⟩
      exact hj hjzero
  · rintro (⟨⟨hjpos, hinf⟩, -⟩ | ⟨⟨hjzero, heq, hopen⟩, -⟩)
    · exact (jumpReturnPairs_iff Z hZ).mp ⟨hαβ, hjpos, hinf⟩ |>.2
    · have hleft : Function.leftLim Z α = Z α := by
        change Z α - Function.leftLim Z α = 0 at hjzero
        linarith
      apply (isFirstReturn_iff Z hjump).mpr
      refine ⟨hαβ, ?_, ?_⟩
      · calc Z β = Z α := heq.symm
          _ = Function.leftLim Z α := hleft.symm
      · intro r hr
        rw [hleft]
        exact hopen r hr

end

end StableLaminations.Proofs.Numbered.Proposition2_12


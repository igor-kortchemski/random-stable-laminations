module

public import StableLaminations.DefsAux
public import BGW.StableTrees.ExcursionHeightJumpClasses
public import BGW.StableTrees.ExcursionHeightJumpClassesAuxNormalize
public import BGW.StableTrees.ExcursionHeightJumpClassesAuxLeftDrop

/-!
# Proof of `StableLaminations.proposition_4_1`

The stopped exploration identities give the record window at every jump and strict height drops
on both exterior sides.  We use the library's host-jump argument and translate its first return
and window infimum to the frozen notation.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.ExcursionHeightJumpClasses
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition4_1

-- Copied from random-trees-lean, BGW/StableTrees/ExcursionHeightJumpClassesAuxNormalize.lean (private there). -/
/-- Return, record, infinitude and exterior drops in local path coordinates. -/
def HostJumpGeometryCopy (θ : ℝ) (f : DLoc) (s : ℝ≥0) : Prop :=
  ∃ b : ℝ≥0, s < b ∧ f.1 b = Function.leftLim f.1 s ∧
    (∀ v ∈ Ioo s b, Function.leftLim f.1 s < f.1 v) ∧
    (∀ v ∈ Icc s b, heightLoc θ f s ≤ heightLoc θ f v ∧
      (heightLoc θ f v = heightLoc θ f s ↔ f.1 v = futureInf f v s)) ∧
    Set.Infinite {v | v ∈ Icc s b ∧ heightLoc θ f v = heightLoc θ f s} ∧
    (∀ l < s, ∃ v ∈ Icc l s, heightLoc θ f v < heightLoc θ f s) ∧
    (∀ r > b, ∃ v ∈ Icc b r, heightLoc θ f v < heightLoc θ f s)

private theorem exists_rat_largeJumpTime_copy (f : DLoc) {s : ℝ≥0}
    (hj : Function.leftLim f.1 s < f.1 s) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ ∃ n : ℕ, largeJumpTime f q (n + 1) = (s : ℝ≥0∞) := by
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := le_antisymm h zero_le
    rw [he, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)] at hj
    exact (lt_irrefl _) hj
  obtain ⟨q, hq, hqj⟩ := exists_rat_btwn (sub_pos.mpr hj : 0 < physicalJumpSize f s)
  let A := largeJumpTimeSet f (q : ℝ) s
  have hA : A.Finite := largeJumpTimeSet_finite hq f s
  have hmem : s ∈ A := ⟨⟨hs, le_rfl⟩, hqj⟩
  let e := hA.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hA).symm
  have hse : s ∈ range e := by
    rw [Finset.range_orderEmbOfFin]
    exact hA.mem_toFinset.mpr hmem
  obtain ⟨i, hi⟩ := hse
  have he (j : Fin (largeJumpCount f (q : ℝ) s)) :
      largeJumpPartition f (q : ℝ) s j.castSucc.succ = e j := by
    classical
    revert j
    unfold largeJumpCount
    intro j
    rw [largeJumpPartition]
    unfold largeJumpCount
    rw [dite_eq_left hA, Fin.cases_succ, Fin.lastCases_castSucc]
  refine ⟨q, hq, i, (largeJumpPartition_interior_eq hq f s i).symm.trans ?_⟩
  exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) ((he i).trans hi)

-- Copied from random-trees-lean, BGW/StableTrees/ExcursionHeightJumpClassesAuxNormalize.lean (private there). -/
/-- Record geometry and both exterior drops hold simultaneously at all host upward jumps. -/
theorem ae_hostJumpGeometry_copy {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hrestart : ∀ (u : ℝ), 0 < u → ∀ n : ℕ,
      let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
        let s := (S f).toNNReal
        let g := DLoc.shiftAt S f
        ∀ r : ℝ≥0, exploration θ f (s + r) =
          concatAbove (eraseMass (ENNReal.ofReal (-(futureInf g r 0))) (exploration θ f s))
            (exploration θ g r)) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ s : ℝ≥0,
      Function.leftLim f.1 s < f.1 s → HostJumpGeometryCopy θ f s := by
  have hrat (q : ℚ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), 0 < (q : ℝ) →
      ∀ n : ℕ, ∀ s : ℝ≥0, largeJumpTime f q (n + 1) = (s : ℝ≥0∞) →
        Function.leftLim f.1 s < f.1 s → HostJumpGeometryCopy θ f s := by
    by_cases hq : 0 < (q : ℝ)
    · have hN (n : ℕ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
          ∀ s : ℝ≥0, largeJumpTime f q (n + 1) = (s : ℝ≥0∞) →
            Function.leftLim f.1 s < f.1 s → HostJumpGeometryCopy θ f s := by
        let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f q (n + 1)
        filter_upwards [ae_largeJumpTime_record_window hθ hq n,
          ae_largeJumpTime_right_drop hθ hq n, hrestart q hq n, ae_left_drop_at_jumps hθ]
            with f hrecord hright hrestart' hleft
        intro s hs hj
        have hfin : S f < ⊤ := by
          rw [show S f = (s : ℝ≥0∞) from hs]
          exact ENNReal.coe_lt_top
        have htime : (S f).toNNReal = s := by
          rw [show S f = (s : ℝ≥0∞) from hs, ENNReal.toNNReal_coe]
        let g := DLoc.shiftAt S f
        let J := (physicalJumpSize f s).toNNReal
        have hJ : (J : ℝ) = f.1 s - Function.leftLim f.1 s :=
          Real.coe_toNNReal _ (sub_nonneg.mpr hj.le)
        have hg : g = DLoc.shift s f := congrArg (fun t => DLoc.shift t f) htime
        have hrec := hrecord hfin
        dsimp only at hrec
        change ∃ d : ℝ≥0, 0 < d ∧
          firstHitBelow (physicalJumpSize f (S f).toNNReal).toNNReal g = (d : WithTop ℝ≥0) ∧
          f.1 ((S f).toNNReal + d) = Function.leftLim f.1 (S f).toNNReal ∧
          _ at hrec
        rw [htime] at hrec
        obtain ⟨d, hd, hhit, hdval, hw, hinf⟩ := hrec
        have hdrop := hright hfin (hrestart' hfin)
        change ∀ d : ℝ≥0,
          firstHitBelow (physicalJumpSize f (S f).toNNReal).toNNReal g = (d : WithTop ℝ≥0) →
            ∀ r > d, ∃ v ∈ Icc d r, heightLoc θ f ((S f).toNNReal + v) <
              heightLoc θ f (S f).toNNReal at hdrop
        rw [htime] at hdrop
        let b := s + d
        have hsb : s < b := lt_add_of_pos_right _ hd
        refine ⟨b, hsb, hdval, ?_, ?_, ?_, hleft s hj, ?_⟩
        · intro v hv
          have hsum : s + (v - s) = v := add_tsub_cancel_of_le hv.1.le
          by_contra! hlow
          have hgval : g.1 (v - s) ≤ -(J : ℝ) := by
            rw [hg]
            change f.1 (s + (v - s)) - f.1 s ≤ _
            rw [hsum, hJ]
            linarith only [hlow]
          have hh : firstHitBelow J g ≤ ((v - s : ℝ≥0) : WithTop ℝ≥0) :=
            sInf_le ⟨v - s, rfl, hgval⟩
          rw [hhit] at hh
          exact hv.2.not_ge (hsum ▸ add_le_add_right (WithTop.coe_le_coe.mp hh) s)
        · intro v hv
          have hsum : s + (v - s) = v := add_tsub_cancel_of_le hv.1
          have hage : v - s ≤ d := by
            have hl := tsub_le_tsub_right hv.2 s
            simpa only [b, add_tsub_cancel_left] using hl
          have hh := hw (v - s) ⟨zero_le, hage⟩
          have he := futureInf_shift_window f s (v - s) (u := 0) zero_le
          rw [add_zero, hsum, ← hg, futureInf_zero_eq_runningInf] at he
          have hgv : g.1 (v - s) = f.1 v - f.1 s := by
            rw [hg]
            change f.1 (s + (v - s)) - f.1 s = _
            rw [hsum]
          rw [hsum, hgv] at hh
          refine ⟨hh.1, hh.2.trans ?_⟩
          rw [he]
          constructor <;> intro h <;> linarith only [h]
        · have hinj : Function.Injective (fun v : ℝ≥0 => s + v) :=
            fun _ _ he => add_left_cancel he
          apply (hinf.image hinj.injOn).mono
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨⟨le_add_right le_rfl, add_le_add_right hv.1.2.le _⟩, hv.2.2⟩
        · intro r hr
          have hsR : s ≤ r := hsb.le.trans hr.le
          have hsum : s + (r - s) = r := add_tsub_cancel_of_le hsR
          have hrd : d < r - s := by
            have hh := tsub_lt_tsub_right_of_le hsb.le hr
            simpa only [b, add_tsub_cancel_left] using hh
          obtain ⟨v, hv, he⟩ := hdrop d hhit (r - s) hrd
          exact ⟨s + v, ⟨add_le_add_right hv.1 _, hsum ▸ add_le_add_right hv.2 _⟩, he⟩
      exact (ae_all_iff.mpr hN).mono fun _ hf _ => hf
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hrat] with f hf
  intro s hj
  obtain ⟨q, hq, n, hn⟩ := exists_rat_largeJumpTime_copy f hj
  exact hf q hq n s hn hj

/-- The first return constructed from the exploration process is the exact-level infimum. -/
private theorem firstReturn_eq_sInf_level_local {Z : DLoc} {a b : ℝ≥0} (hab : a < b)
    (hb : Z.1 b = Function.leftLim Z.1 a)
    (hbefore : ∀ v ∈ Set.Ioo a b, Function.leftLim Z.1 a < Z.1 v) :
    b = sInf {r : ℝ≥0 | a < r ∧ Z.1 r = Function.leftLim Z.1 a} := by
  apply le_antisymm
  · refine le_csInf (s := {r : ℝ≥0 | a < r ∧ Z.1 r = Function.leftLim Z.1 a})
      ⟨b, hab, hb⟩ ?_
    intro r hr
    by_contra! hrb
    exact (not_lt_of_ge hr.2.le) (hbefore r ⟨hr.1, hrb⟩)
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hab, hb⟩

/-- **Proposition 4.1.** Record heights at a jump and strict exterior drops. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ s : ℝ≥0, Function.leftLim f.1 s < f.1 s →
      let H := heightLoc θ f
      let t : ℝ≥0 := sInf {u : ℝ≥0 | s < u ∧ f.1 u = Function.leftLim f.1 s}
      (∀ u, s ≤ u → u ≤ t → H s ≤ H u ∧ (H u = H s ↔ f.1 u = ⨅ r : Set.Icc s u, f.1 r)) ∧
        (∀ α < s, ⨅ r : Set.Icc α s, H r < H s) ∧
        ∀ u, t < u → ⨅ r : Set.Icc s u, H r < H s := by
  have hrestart : ∀ (u : ℝ), 0 < u → ∀ n : ℕ,
      let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
        let s := (S f).toNNReal
        let g := DLoc.shiftAt S f
        ∀ r : ℝ≥0, exploration θ f (s + r) =
          concatAbove (eraseMass (ENNReal.ofReal (-(futureInf g r 0))) (exploration θ f s))
            (exploration θ g r) := by
    intro u hu n
    exact (ae_largeJumpTime_exploration_restart ⟨hθ.1, hθ.2.le⟩ hu n).mono
      fun _ hf hfin => (hf hfin).1
  filter_upwards [ae_hostJumpGeometry_copy hθ hrestart] with f hf
  intro s hj
  obtain ⟨b, hsb, hb, hbefore, hrecord, -, hleft, hright⟩ := hf s hj
  have ht := firstReturn_eq_sInf_level_local hsb hb hbefore
  dsimp only
  rw [← ht]
  refine ⟨?_, ?_, ?_⟩
  · intro u hsu hub
    have hh := hrecord u ⟨hsu, hub⟩
    refine ⟨hh.1, ?_⟩
    have he := hh.2
    unfold futureInf at he
    rw [min_eq_left hsu] at he
    exact he
  · intro α hα
    let _ : Nonempty (Set.Icc α s) := ⟨⟨α, le_rfl, hα.le⟩⟩
    obtain ⟨v, hv, hvlt⟩ := hleft α hα
    apply (ciInf_lt_iff (isCompact_range ((continuous_heightLoc θ f).comp
      continuous_subtype_val)).isBounded.bddBelow).2
    exact ⟨⟨v, hv⟩, hvlt⟩
  · intro u hbu
    let _ : Nonempty (Set.Icc s u) := ⟨⟨s, le_rfl, hsb.le.trans hbu.le⟩⟩
    obtain ⟨v, hv, hvlt⟩ := hright u hbu
    apply (ciInf_lt_iff (isCompact_range ((continuous_heightLoc θ f).comp
      continuous_subtype_val)).isBounded.bddBelow).2
    exact ⟨⟨v, hsb.le.trans hv.1, hv.2⟩, hvlt⟩

end StableLaminations.Proofs.Numbered.Proposition4_1

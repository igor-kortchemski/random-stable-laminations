module

public import StableLaminations.Proofs.Numbered.Proposition4_1
public import BGW.StableTrees.StablePositiveJumps
public import BGW.StableTrees.StableContinuousMinimum

/-!
# Proof of `StableLaminations.proposition_4_2`

Positive jumps are dense and immediately followed by a path drop.  Together with Proposition 4.1
this gives strict height drops in every window.  A deterministic compact-window construction then
selects nearby non-minimal endpoints at one common height.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition4_2

open Proposition4_1

/-- Strict height drops, with an intermediate time, occur in every open window. -/
private def HeightDropsDenselyLoc (H : ℝ≥0 → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s < t → ∃ q ∈ Ioo s t, ∃ v ∈ Ioo q t, H v < H q

/-- Copied from random-trees-lean, BGW/StableTrees/ExcursionHeightJumpClassesAuxNormalize.lean
(private there). -/
private theorem futureInf_eq_eval_iff_copy (f : DLoc) {s r : ℝ≥0} (hsr : s ≤ r) :
    f.1 r = futureInf f r s ↔ ∀ v ∈ Icc s r, f.1 r ≤ f.1 v := by
  constructor
  · intro he v hv
    rw [he]
    exact futureInf_le_eval f r s v ⟨(min_le_left _ _).trans hv.1, hv.2⟩
  · intro he
    apply le_antisymm _ (futureInf_le_eval f r s r ⟨min_le_right _ _, le_rfl⟩)
    let : Nonempty (Icc (min s r) r) := ⟨⟨r, min_le_right _ _, le_rfl⟩⟩
    apply le_ciInf
    intro v
    have hv : s ≤ (v : ℝ≥0) := by
      simpa only [min_eq_left hsr] using v.2.1
    exact he v ⟨hv, v.2.2⟩

/-- Dense jumps, immediate path drops and the jump geometry give dense strict height drops. -/
private theorem heightDropsDenselyLoc_of_jumpGeometry {θ : ℝ} {f : DLoc}
    (hdense : ∀ a b : ℝ≥0, a < b → ∃ s ∈ Ioo a b, Function.leftLim f.1 s < f.1 s)
    (hafter : ∀ a : ℝ≥0, 0 < a → Function.leftLim f.1 a < f.1 a →
      ∀ b > a, ∃ x ∈ Ioo a b, f.1 x < f.1 a)
    (hb : ∀ a : ℝ≥0, Function.leftLim f.1 a < f.1 a → HostJumpGeometryCopy θ f a) :
    HeightDropsDenselyLoc (heightLoc θ f) := by
  let H := heightLoc θ f
  have jump_in (u v : ℝ≥0) (huv : u < v) :
      ∃ a ∈ Ioo u v, Function.leftLim f.1 a < f.1 a := hdense u v huv
  intro s t hst
  by_contra! hmono
  have returns_after {a : ℝ≥0} (ha : a ∈ Ioo s t) (hja : Function.leftLim f.1 a < f.1 a) :
      ∃ b, t ≤ b ∧ a < b ∧ ∀ v ∈ Ioo a b, Function.leftLim f.1 a < f.1 v := by
    obtain ⟨b, hab, hbval, hbefore, hrecord, -, hleft, -⟩ := hb a hja
    refine ⟨b, ?_, hab, hbefore⟩
    by_contra! hbt
    obtain ⟨c, hc, hjc⟩ := jump_in a b hab
    have hbmin : f.1 b = futureInf f b a := by
      rw [futureInf_eq_eval_iff_copy f hab.le]
      intro v hv
      rcases hv.1.eq_or_lt with hva | hav
      · rw [← hva, hbval]
        exact hja.le
      rcases hv.2.eq_or_lt with hvb | hvb
      · rw [← hvb]
      · rw [hbval]
        exact (hbefore v ⟨hav, hvb⟩).le
    have hval : H a = H b := ((hrecord b ⟨hab.le, le_rfl⟩).2.mpr hbmin).symm
    have hac : H a ≤ H c := hmono a ha c
      ⟨hc.1, hc.2.trans hbt⟩
    have hcb : H c ≤ H b := hmono c ⟨ha.1.trans hc.1, hc.2.trans hbt⟩ b ⟨hc.2, hbt⟩
    have hacEq : H a = H c := le_antisymm hac (hcb.trans_eq hval.symm)
    obtain ⟨d, hdb, hdc, -, -, -, hcdrop, -⟩ := hb c hjc
    obtain ⟨v, hv, hvlt⟩ := hcdrop a hc.1
    have hvle : H a ≤ H v := (hrecord v ⟨hv.1, hv.2.trans hc.2.le⟩).1
    exact hvlt.not_ge (hacEq.ge.trans hvle)
  obtain ⟨a, ha, hja⟩ := jump_in s t hst
  obtain ⟨q, haq, hqt⟩ := exists_between ha.2
  obtain ⟨x, hx, hxa⟩ := hafter a (bot_le.trans_lt ha.1) hja q haq
  have hax : a < x := hx.1
  have hxt : x < t := hx.2.trans hqt
  have hnear : ∀ᶠ r in 𝓝[>] a, f.1 x < f.1 r :=
    f.2.isRightContinuous a |>.eventually (lt_mem_nhds hxa)
  obtain ⟨v, hav, hv⟩ := (nhdsGT_basis_of_exists_gt ⟨x, hax⟩).mem_iff.mp hnear
  obtain ⟨c, hc, hjc⟩ := jump_in a (min v x) (lt_min hav hax)
  have hcx := hc.2.trans_le (min_le_right v x)
  obtain ⟨b, htb, hcb, hbefore⟩ := returns_after ⟨ha.1.trans hc.1, hcx.trans hxt⟩ hjc
  have hstrict := hbefore x ⟨hcx, hxt.trans_le htb⟩
  apply hstrict.not_ge
  let _ := nhdsLT_neBot_of_exists_lt ⟨a, hc.1⟩
  apply ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim c)
  filter_upwards [Ioo_mem_nhdsLT hc.1] with r hr
  exact (hv ⟨hr.1, hr.2.trans (hc.2.trans_le (min_le_left v x))⟩).le

/-- The last low-altitude time before a high point is not a local minimum. -/
private theorem exists_left_height_boundary {H : ℝ≥0 → ℝ} (hcont : Continuous H)
    {s q : ℝ≥0} (hsq : s < q) {h : ℝ} (hs : H s < h) (hq : h < H q) :
    ∃ a ∈ Ioo s q, H a = h ∧ ¬ IsLocalMin H a ∧ ∀ x ∈ Icc a q, h ≤ H x := by
  let U : Set ℝ≥0 := {x | s ≤ x ∧ x < q ∧ H x < h}
  have hsU : s ∈ U := ⟨le_rfl, hsq, hs⟩
  have hUsub : closure U ⊆ Icc s q := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact ⟨hx.1, hx.2.1.le⟩
  obtain ⟨a, ha⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure hUsub).exists_isGreatest
    ⟨s, subset_closure hsU⟩
  have ha' : s ≤ a ∧ a ≤ q ∧ H a ≤ h := by
    have hmem := hUsub ha.1
    refine ⟨hmem.1, hmem.2, ?_⟩
    apply closure_minimal (s := U) _ (isClosed_le hcont continuous_const) ha.1
    intro x hx
    exact hx.2.2.le
  have haq : a < q := ha'.2.1.lt_of_ne (fun heq => hq.not_ge (heq ▸ ha'.2.2))
  have hsa : s < a := by
    let _ := nhdsGT_neBot_of_exists_gt ⟨q, hsq⟩
    have hnear : ∀ᶠ x in 𝓝[>] s, H x < h :=
      (hcont.continuousAt.eventually (gt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hxh, hx⟩ := (hnear.and (Ioo_mem_nhdsGT hsq)).exists
    exact hx.1.trans_le (ha.2 (subset_closure (show x ∈ U from ⟨hx.1.le, hx.2, hxh⟩)))
  have hav : H a = h := by
    refine ha'.2.2.eq_of_not_lt ?_
    intro hlt
    let _ := nhdsGT_neBot_of_exists_gt ⟨q, haq⟩
    have hnear : ∀ᶠ x in 𝓝[>] a, H x < h :=
      (hcont.continuousAt.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hxh, hx⟩ := (hnear.and (Ioo_mem_nhdsGT haq)).exists
    exact hx.1.not_ge (ha.2 (subset_closure (show x ∈ U from
      ⟨ha'.1.trans hx.1.le, hx.2, hxh⟩)))
  refine ⟨a, ⟨hsa, haq⟩, hav, ?_, ?_⟩
  · intro hlocal
    have hf := mem_closure_iff_frequently.mp ha.1
    exact hf (hlocal.mono fun x hx hxU => hxU.2.2.not_ge (hav ▸ hx))
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hax
    · exact hav.ge
    rcases hx.2.lt_or_eq with hxq | rfl
    · by_contra! hxh
      exact hax.not_ge
        (ha.2 (subset_closure (show x ∈ U from ⟨ha'.1.trans hax.le, hxq, hxh⟩)))
    · exact hq.le

/-- The first low-altitude time after a high point is not a local minimum. -/
private theorem exists_right_height_boundary {H : ℝ≥0 → ℝ} (hcont : Continuous H)
    {q t : ℝ≥0} (hqt : q < t) {h : ℝ} (ht : H t < h) (hq : h < H q) :
    ∃ b ∈ Ioo q t, H b = h ∧ ¬ IsLocalMin H b ∧ ∀ x ∈ Icc q b, h ≤ H x := by
  have hnear : ∀ᶠ x in 𝓝 q, h < H x :=
    hcont.continuousAt.eventually (lt_mem_nhds hq)
  obtain ⟨e, hqe, he⟩ := exists_Ico_subset_of_mem_nhds hnear ⟨t, hqt⟩
  let d := min e t
  have hqd : q < d := lt_min hqe hqt
  have hdt : d ≤ t := min_le_right _ _
  let U : Set ℝ≥0 := {x | q < x ∧ x ≤ t ∧ H x < h}
  have htU : t ∈ U := ⟨hqt, le_rfl, ht⟩
  have hUd : ∀ x ∈ U, d ≤ x := by
    intro x hx
    apply le_of_not_gt
    intro hxd
    have hxe : x < e := hxd.trans_le (min_le_left _ _)
    have hxq : q ≤ x := hx.1.le
    exact (he ⟨hxq, hxe⟩).not_ge hx.2.2.le
  have hUsub : closure U ⊆ Icc d t := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact ⟨hUd x hx, hx.2.1⟩
  obtain ⟨b, hb⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure hUsub).exists_isLeast
    ⟨t, subset_closure htU⟩
  have hbmem := hUsub hb.1
  have hb' : d ≤ b ∧ b ≤ t ∧ H b ≤ h := by
    refine ⟨hbmem.1, hbmem.2, ?_⟩
    apply closure_minimal (s := U) _ (isClosed_le hcont continuous_const) hb.1
    intro x hx
    exact hx.2.2.le
  have hqb : q < b := hqd.trans_le hb'.1
  have hbv : H b = h := by
    refine hb'.2.2.eq_of_not_lt ?_
    intro hlt
    let _ := nhdsLT_neBot_of_exists_lt ⟨q, hqb⟩
    have hlow : ∀ᶠ x in 𝓝[<] b, H x < h :=
      (hcont.continuousAt.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hxh, hx⟩ := (hlow.and (Ioo_mem_nhdsLT hqb)).exists
    exact hx.2.not_ge (hb.2 (subset_closure (show x ∈ U from
      ⟨hx.1, hx.2.le.trans hb'.2.1, hxh⟩)))
  have hbt : b < t := hb'.2.1.lt_of_ne (fun heq => ht.ne (heq ▸ hbv))
  refine ⟨b, ⟨hqb, hbt⟩, hbv, ?_, ?_⟩
  · intro hlocal
    have hf := mem_closure_iff_frequently.mp hb.1
    exact hf (hlocal.mono fun x hx hxU => hxU.2.2.not_ge (hbv ▸ hx))
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hxb
    · exact hbv.ge
    rcases hx.1.eq_or_lt with rfl | hqx
    · exact hq.le
    by_contra! hxh
    exact hxb.not_ge (hb.2 (subset_closure (show x ∈ U from
      ⟨hqx, hx.2.trans hb'.2.1, hxh⟩)))

/-- Nearby non-minimal endpoints for a continuous height with dense strict drops. -/
private theorem exists_nearby_endpoints {H : ℝ≥0 → ℝ} (hcont : Continuous H)
    (hdrop : HeightDropsDenselyLoc H) {s t : ℝ≥0} (hst : s < t) (hend : H s = H t)
    (hstrict : ∀ u ∈ Ioo s t, H s < H u) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ≥0, s < a ∧ b < t ∧ dist s a < ε ∧ dist t b < ε ∧ a < b ∧
      ¬ IsLocalMin H a ∧ ¬ IsLocalMin H b ∧ H a = H b ∧
      (∀ x ∈ Icc a b, H a ≤ H x) ∧ ∃ v ∈ Ioo a b, H v = H a := by
  obtain ⟨z, hsz, hzt⟩ := exists_between hst
  obtain ⟨c, hc, hscd⟩ : ∃ c ∈ Ioo s z, dist c s < ε := by
    let _ := nhdsGT_neBot_of_exists_gt ⟨z, hsz⟩
    have hi : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s z := Ioo_mem_nhdsGT hsz
    exact (hi.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hε))).exists
  obtain ⟨d, hd, hdtd⟩ : ∃ d ∈ Ioo z t, dist d t < ε := by
    let _ := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    have hi : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo z t := Ioo_mem_nhdsLT hzt
    exact (hi.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))).exists
  have hcd := hc.2.trans hd.1
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hcd.le) hcont.continuousOn
  have hsm := hstrict m ⟨hc.1.trans_le hm.1, hm.2.trans_lt hd.2⟩
  have hsm' : ∀ᶠ x in 𝓝 s, H x < H m :=
    hcont.continuousAt.eventually (gt_mem_nhds hsm)
  obtain ⟨e, hse, hnear⟩ := exists_Ico_subset_of_mem_nhds hsm' ⟨c, hc.1⟩
  obtain ⟨q, hq, w, hw, hwval⟩ := hdrop s (min e c) (lt_min hse hc.1)
  have hqc := hq.2.trans_le (min_le_right e c)
  have hqm : H q < H m := hnear ⟨hq.1.le, hq.2.trans_le (min_le_left e c)⟩
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hqc.le) hcont.continuousOn
  have hvq : H v < H q :=
    (hvmin (show w ∈ Icc q c from ⟨hw.1.le, hw.2.le.trans (min_le_right _ _)⟩)).trans_lt hwval
  have hvm := hvq.trans hqm
  have hsv := hstrict v ⟨hq.1.trans_le hv.1, hv.2.trans_lt (hcd.trans hd.2)⟩
  obtain ⟨a, ha, hav, hna, hleft⟩ := exists_left_height_boundary hcont hq.1 hsv hvq
  obtain ⟨b, hb, hbv, hnb, hright⟩ := exists_right_height_boundary hcont hd.2
    (hend ▸ hsv) (hvm.trans_le (hmin (right_mem_Icc.mpr hcd.le)))
  have havb : v ∈ Ioo a b := ⟨ha.2.trans_le hv.1, hv.2.trans_lt (hcd.trans hb.1)⟩
  have hall (x : ℝ≥0) (hx : x ∈ Icc a b) : H v ≤ H x := by
    by_cases hxq : x ≤ q
    · exact hleft x ⟨hx.1, hxq⟩
    by_cases hxc : x ≤ c
    · exact hvmin ⟨le_of_not_ge hxq, hxc⟩
    by_cases hxd : x ≤ d
    · exact hvm.le.trans (hmin ⟨le_of_not_ge hxc, hxd⟩)
    · exact hright x ⟨le_of_not_ge hxd, hx.2⟩
  have hab : a < b := havb.1.trans havb.2
  have hsa_dist : dist s a < ε := by
    have hsc : (s : ℝ) ≤ c := hc.1.le
    have hsa : (s : ℝ) ≤ a := ha.1.le
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsa)]
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsc)] at hscd
    have hac : (a : ℝ) ≤ c := (ha.2.trans hqc).le
    linarith
  refine ⟨a, b, ha.1, hb.2, hsa_dist, ?_, hab, hna, hnb, hav.trans hbv.symm, ?_, v, havb, hav.symm⟩
  · have hbt : (b : ℝ) ≤ t := hb.2.le
    have hdt : (d : ℝ) ≤ t := hd.2.le
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbt)]
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdt)] at hdtd
    have hdb : (d : ℝ) ≤ b := hb.1.le
    linarith
  · intro x hx
    exact hav.symm ▸ hall x hx

/-- **Proposition 4.2.** Approximation of a consecutive chord by a nondegenerate chord. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      let H := heightLoc θ f
      ∀ s t : ℝ≥0, s < t → H s = H t → (∀ u, s < u → u < t → H s < H u) →
        ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - s) / 2 →
          ∃ s' t' : ℝ≥0, (s : ℝ) < s' ∧ (s' : ℝ) < s + ε ∧ (t : ℝ) - ε < t' ∧ t' < t ∧ s' < t' ∧
            ¬ IsLocalMin H s' ∧ ¬ IsLocalMin H t' ∧
            H s' = H t' ∧ H s' = (⨅ r : Set.Icc s' t', H r) ∧
            ∃ v, s' < v ∧ v < t' ∧ H v = H s' := by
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
  filter_upwards [ae_hostJumpGeometry_copy hθ hrestart,
    ae_forall_exists_pos_jump ⟨hθ.1, hθ.2.le⟩ hθ.2,
    ae_regular_after_jumps_stableLocalLaw ⟨hθ.1, hθ.2.le⟩] with f hb hdense hreg
  have hafter : ∀ a : ℝ≥0, 0 < a → Function.leftLim f.1 a < f.1 a →
      ∀ b > a, ∃ x ∈ Ioo a b, f.1 x < f.1 a := by
    intro a ha hja b hab
    obtain ⟨d, hd, hdb, hdrop⟩ := (hreg a ha hja.ne' (b - a) (tsub_pos_of_lt hab)).1
    refine ⟨a + d, ⟨lt_add_of_pos_right _ hd, ?_⟩, hdrop⟩
    have hlt : a + d < a + (b - a) := add_lt_add_right hdb a
    rwa [add_tsub_cancel_of_le hab.le] at hlt
  have hdrops := heightDropsDenselyLoc_of_jumpGeometry hdense hafter hb
  dsimp only
  intro s t hst hend hstrict ε hε hεhalf
  have hstrict' : ∀ u ∈ Ioo s t, heightLoc θ f s < heightLoc θ f u :=
    fun u hu => hstrict u hu.1 hu.2
  obtain ⟨a, b, hsa, hbt, hsaε, htbε, hab, hna, hnb, heq, hbound, v, hv, hva⟩ :=
    exists_nearby_endpoints (continuous_heightLoc θ f) hdrops hst hend hstrict' ε hε
  have hsa' : (a : ℝ) < s + ε := by
    rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (show (s : ℝ) < a from hsa)), neg_sub] at hsaε
    linarith
  have htb' : (t : ℝ) - ε < b := by
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (show (b : ℝ) < t from hbt))] at htbε
    linarith
  have hmin : heightLoc θ f a = ⨅ r : Set.Icc a b, heightLoc θ f r := by
    let _ : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
    apply le_antisymm
    · exact le_ciInf fun r => hbound r r.2
    · exact ciInf_le (isCompact_range ((continuous_heightLoc θ f).comp
        continuous_subtype_val)).isBounded.bddBelow (⟨a, le_rfl, hab.le⟩ : Set.Icc a b)
  exact ⟨a, b, hsa, hsa', htb', hbt, hab, hna, hnb, heq, hmin, v, hv.1, hv.2, hva⟩

end StableLaminations.Proofs.Numbered.Proposition4_2

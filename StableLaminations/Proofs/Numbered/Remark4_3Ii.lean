module

public import StableLaminations.DefsAux
public import BGW.Laminations.StableHeightChordRelation
public import BGW.Laminations.StableHeightChordRelationAux

/-!
# Proof of `StableLaminations.remark_4_3_ii`

The jump extrema imply that the continuous height has strict drops in every time window.  The
library's deterministic boundary construction then gives the required nearby chord.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open BGW.Laminations.StableHeightChordRelationAux
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark4_3Ii

/-- Pointwise jump extrema for a continuous height. -/
private def HeightJumpExtremaCopy (Z : D 1 ℝ) (H : C(unitInterval, ℝ)) : Prop :=
  (∀ u : unitInterval,
    (∃ s ∈ {r | (u, r) ∈ continuousChordRelation H},
      ∃ t ∈ {r | (u, r) ∈ continuousChordRelation H}, s ≠ t ∧ s ≠ u ∧ t ≠ u) →
      ∃ a ∈ {r | (u, r) ∈ continuousChordRelation H}, 0 < pathJump Z a) ∧
    ∀ a : unitInterval, 0 < pathJump Z a →
      ∃ b : unitInterval, IsFirstReturn Z a b ∧
        Set.Infinite {r | (a, r) ∈ continuousChordRelation H} ∧
        IsLeast {r | (a, r) ∈ continuousChordRelation H} a ∧
        IsGreatest {r | (a, r) ∈ continuousChordRelation H} b

/-- Copied from random-trees-lean, BGW/Laminations/StableHeightChordRelation.lean (private there). -/
private theorem heightDropsDensely_of_bridge_copy {Z : D 1 ℝ} {H : C(unitInterval, ℝ)}
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hafter : DropsAfterPositiveJump Z) (hb : HeightJumpExtremaCopy Z H) :
    StableHeightChordRelationAux.HeightDropsDensely H := by
  have jump_in (u v : unitInterval) (huv : u < v) :
      ∃ a ∈ Ioo u v, 0 < pathJump Z a := by
    obtain ⟨w, hw⟩ := exists_between huv
    obtain ⟨a, ha, hne⟩ := dense_iff_inter_open.mp hdense (Ioo u v) isOpen_Ioo ⟨w, hw⟩
    exact ⟨a, ha, lt_of_le_of_ne (sub_nonneg.mpr (hjump a)) hne.symm⟩
  intro s t hst
  by_contra! hmono
  have returns_after {a : unitInterval} (ha : a ∈ Ioo s t) (hja : 0 < pathJump Z a) :
      ∃ b, t ≤ b ∧ IsFirstReturn Z a b := by
    obtain ⟨b, hfr, _, _, hgreatest⟩ := hb.2 a hja
    refine ⟨b, ?_, hfr⟩
    by_contra! hbt
    obtain ⟨c, hc, hjc⟩ := jump_in a b hfr.1
    have hab : (a, b) ∈ continuousChordRelation H := hgreatest.1
    have hval : H a = H b := by
      simpa only [min_eq_left hfr.1.le, max_eq_right hfr.1.le] using hab.1
    have hac : (a, c) ∈ continuousChordRelation H := by
      apply StableHeightChordRelationAux.mem_continuousChordRelation_of_le H hc.1.le
      · have hcb := hmono c ⟨ha.1.trans hc.1, hc.2.trans hbt⟩ b ⟨hc.2, hbt⟩
        have hac := hmono a ha c ⟨hc.1, hc.2.trans hbt⟩
        exact le_antisymm hac (hcb.trans hval.ge)
      · intro r hr
        exact height_le_of_mem_continuousChordRelation H hfr.1.le hab
          ⟨hr.1, hr.2.trans hc.2.le⟩
    obtain ⟨_, _, _, hcleast, _⟩ := hb.2 c hjc
    exact hc.1.not_ge (hcleast.2 ((continuousChordRelation_symm H).mp hac))
  obtain ⟨a, ha, hja⟩ := jump_in s t hst
  obtain ⟨q, haq, hqt⟩ := exists_between ha.2
  have hε : 0 < (q : ℝ) - a := sub_pos.mpr haq
  have hε' : (q : ℝ) - a ≤ 1 - a := sub_le_sub_right q.2.2 _
  have hbelow := hafter a (bot_le.trans_lt ha.1) (ha.2.trans_le le_top) hja _ hε hε'
  rw [show (a : ℝ) + ((q : ℝ) - a) = q by ring] at hbelow
  have hne : {x : unitInterval | (x : ℝ) ∈ Icc (a : ℝ) q}.Nonempty :=
    ⟨a, ⟨le_rfl, haq.le⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := exists_lt_of_csInf_lt (hne.image Z) hbelow
  have hax : a < x := hx.1.lt_of_ne (fun h => hxa.ne (congrArg Z (Subtype.ext h)).symm)
  have hxt : x < t := (show x ≤ q from hx.2).trans_lt hqt
  have hnear : ∀ᶠ r in 𝓝[>] a, Z x < Z r :=
    (isCadlag Z).isRightContinuous a |>.eventually (lt_mem_nhds hxa)
  obtain ⟨v, hav, hv⟩ := (nhdsGT_basis_of_exists_gt ⟨x, hax⟩).mem_iff.mp hnear
  obtain ⟨c, hc, hjc⟩ := jump_in a (min v x) (lt_min hav hax)
  have hcx := hc.2.trans_le (min_le_right v x)
  obtain ⟨b, htb, hfr⟩ := returns_after ⟨ha.1.trans hc.1, hcx.trans hxt⟩ hjc
  have hstrict := ((isFirstReturn_iff Z hjump).mp hfr).2.2 x ⟨hcx, hxt.trans_le htb⟩
  apply hstrict.not_ge
  let _ := nhdsLT_neBot_of_exists_lt ⟨a, hc.1⟩
  apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim c)
  filter_upwards [Ioo_mem_nhdsLT hc.1] with r hr
  exact (hv ⟨hr.1, hr.2.trans (hc.2.trans_le (min_le_left v x))⟩).le

/-- **Remark 4.3 (2).** Nearby non-minimal endpoints of a nondegenerate height class. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      ∀ s t : unitInterval, s < t → p.2 s = p.2 t → (∀ u ∈ Set.Ioo s t, p.2 s < p.2 u) →
        ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - s) / 2 →
          ∃ s' t' : unitInterval, (s : ℝ) < s' ∧ (s' : ℝ) < s + ε ∧ (t : ℝ) - ε < t' ∧ t' < t ∧
            s' < t' ∧ ¬ IsLocalMin p.2 s' ∧ ¬ IsLocalMin p.2 t' ∧
            p.2 s' = p.2 t' ∧ p.2 s' = (⨅ r : Set.Icc s' t', p.2 r) ∧
            ∃ v ∈ Set.Ioo s' t', p.2 v = p.2 s' := by
  filter_upwards [ae_heightChordRelation_jump_extrema hθ,
    StableHeightChordRelationAux.ae_stableLaminationRegularity_excLaw hθ,
    StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ] with p hb hreg hpath
  have hdrops := heightDropsDensely_of_bridge_copy hpath.2 hreg.1 hreg.2.2.1 hb
  have happrox := StableHeightChordRelationAux.heightStrictApproximation_of_drops hdrops
  intro s t hst hend hstrict ε hε hεhalf
  obtain ⟨a, b, hsa, hbt, hsaε, htbε, hab, hna, hnb, v, hv, hav⟩ :=
    happrox s t hst hend hstrict ε hε
  have hsa' : (a : ℝ) < s + ε := by
    have hd : dist s a = (a : ℝ) - (s : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (show (s : ℝ) < a from hsa)), neg_sub]
    rw [hd] at hsaε
    linarith
  have htb' : (t : ℝ) - ε < b := by
    have hd : dist t b = (t : ℝ) - (b : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (show (b : ℝ) < t from hbt))]
    rw [hd] at htbε
    linarith
  have hablt : a < b := by
    apply lt_of_not_ge
    intro hba
    have hba' : (b : ℝ) ≤ a := hba
    linarith
  have heq : p.2 a = p.2 b := by
    simpa only [min_eq_left hablt.le, max_eq_right hablt.le] using hab.1
  have hvr : p.2 v = p.2 a := by
    simpa only [min_eq_left hv.1.le, max_eq_right hv.1.le] using hav.1.symm
  have hmin : p.2 a = ⨅ r : Set.Icc a b, p.2 r := by
    let _ : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hablt.le⟩⟩
    apply le_antisymm
    · exact le_ciInf fun r => height_le_of_mem_continuousChordRelation p.2 hablt.le hab r.2
    · exact ciInf_le (isCompact_range (p.2.continuous.comp continuous_subtype_val)).isBounded.bddBelow
        (⟨a, le_rfl, hablt.le⟩ : Set.Icc a b)
  refine ⟨a, b, hsa, hsa', htb', hbt, hablt, hna, hnb, heq, hmin, v, hv, hvr⟩

end StableLaminations.Proofs.Numbered.Remark4_3Ii

module

public import StableLaminations.DefsAux
public import BGW.StableTrees.ExcursionHeightJumpClasses

/-!
# Proof of `StableLaminations.remark_4_3_i`

The library's joint-excursion jump geometry supplies the first return and the height bounds.
We identify its first return with the subtype infimum used in Remark 4.3 and turn the pointwise
height drops into strict bounds for the indexed infima.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark4_3I

/-- A first return to at most the left limit is the infimum of the exact-level hitting times when
all jumps are nonnegative. -/
theorem firstReturn_eq_sInf_level {Z : D 1 ℝ} {a b : unitInterval}
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hfr : IsUnitFirstReturn Z a b) :
    b = sInf {r : unitInterval | a < r ∧ Z r = Function.leftLim Z a} := by
  have hfr' := (isFirstReturn_iff Z hjump).mp hfr
  apply le_antisymm
  · apply le_sInf
    intro r hr
    by_contra! hrb
    exact (not_lt_of_ge hr.2.le) (hfr'.2.2 r ⟨hr.1, hrb⟩)
  · exact sInf_le ⟨hfr'.1, hfr'.2.1⟩

/-- **Remark 4.3 (1).** The height bounds at a jump and before and after its first return. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))), ∀ s : unitInterval,
      0 < pathJump p.1 s →
      let t : unitInterval := sInf {u : unitInterval | s < u ∧ p.1 u = Function.leftLim p.1 s}
      (∀ u, s ≤ u → u ≤ t → p.2 s ≤ p.2 u ∧ (p.2 u = p.2 s ↔ p.1 u = cadlagWindowInf p.1 s u)) ∧
        (∀ α < s, ⨅ r : Set.Icc α s, p.2 r < p.2 s) ∧
        ∀ u, t < u → ⨅ r : Set.Icc s u, p.2 r < p.2 s := by
  filter_upwards [ae_excursionHeight_jumpClasses hθ,
    StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ] with p hp hpath
  intro s hs
  obtain ⟨b, hfr, -, hrecord, hleft, hright⟩ := hp.2 s hs
  have hb := firstReturn_eq_sInf_level hpath.2 hfr
  dsimp only
  rw [← hb]
  refine ⟨fun u hsu hub => hrecord u ⟨hsu, hub⟩, ?_, ?_⟩
  · intro α hα
    let _ : Nonempty (Set.Icc α s) := ⟨⟨α, le_rfl, hα.le⟩⟩
    obtain ⟨v, hv, hvlt⟩ := hleft α hα
    apply (ciInf_lt_iff (isCompact_range (p.2.continuous.comp continuous_subtype_val)).isBounded.bddBelow).2
    exact ⟨⟨v, hv⟩, hvlt⟩
  · intro u hbu
    let _ : Nonempty (Set.Icc s u) := ⟨⟨s, le_rfl, (hfr.1.trans hbu).le⟩⟩
    obtain ⟨v, hv, hvlt⟩ := hright u hbu
    apply (ciInf_lt_iff (isCompact_range (p.2.continuous.comp continuous_subtype_val)).isBounded.bddBelow).2
    exact ⟨⟨v, hfr.1.le.trans hv.1, hv.2⟩, hvlt⟩

end StableLaminations.Proofs.Numbered.Remark4_3I

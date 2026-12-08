module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Remark4_3I

/-!
# Proof of `StableLaminations.proposition_4_4`

The library supplies the almost-sure jump-class extrema. The remaining steps are the cardinality
conversion and the identification of the minimum--maximum pair as a height-coded chord.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition4_4

/-- A set of extended cardinality at least three contains two distinct elements other than a
prescribed one. -/
private theorem exists_two_other {s : Set unitInterval} (hcard : 3 ≤ s.encard) (u : unitInterval) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a ≠ u ∧ b ≠ u := by
  rcases s.finite_or_infinite with hfin | hinf
  · rw [hfin.encard_eq_coe_toFinset_card] at hcard
    have hcard' : 2 < hfin.toFinset.card := by
      exact_mod_cast hcard
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard'
    have ha' := hfin.mem_toFinset.mp ha
    have hb' := hfin.mem_toFinset.mp hb
    have hc' := hfin.mem_toFinset.mp hc
    by_cases hau : a = u
    · subst a
      exact ⟨b, hb', c, hc', hbc, hab.symm, hac.symm⟩
    · by_cases hbu : b = u
      · subst b
        exact ⟨a, ha', c, hc', hac, hau, hbc.symm⟩
      · exact ⟨a, ha', b, hb', hab, hau, hbu⟩
  · obtain ⟨a, ha⟩ := (hinf.sdiff (Set.finite_singleton u)).nonempty
    have hau : a ≠ u := by simpa using ha.2
    obtain ⟨b, hb⟩ := (hinf.sdiff ((Set.finite_singleton u).insert a)).nonempty
    have hbne : b ≠ a ∧ b ≠ u := by
      simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hb.2
    exact ⟨a, ha.1, b, hb.1, hbne.1.symm, hau, hbne.2⟩

/-- **Proposition 4.4.** Jump times and the extrema of continuous-height chord classes. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      let cl : unitInterval → Set unitInterval := fun u => {v | (u, v) ∈ continuousChordRelation p.2}
      (∀ u, 3 ≤ (cl u).encard → ∃ α ∈ cl u, 0 < pathJump p.1 α) ∧
        ∀ α : unitInterval, 0 < pathJump p.1 α →
          let β : unitInterval :=
            sInf {r : unitInterval | α < r ∧ p.1 r = Function.leftLim p.1 α}
          (cl α).Infinite ∧ IsLeast (cl α) α ∧ IsGreatest (cl α) β ∧
            (α, β) ∈ heightChordRelation p.2 := by
  filter_upwards [ae_heightChordRelation_jump_extrema hθ,
    StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ] with p hp hpath
  dsimp only
  refine ⟨?_, ?_⟩
  · intro u hu
    exact hp.1 u (exists_two_other hu u)
  · intro α hα
    obtain ⟨β, hfr, hinf, hleast, hgreatest⟩ := hp.2 α hα
    have hβ := StableLaminations.Proofs.Numbered.Remark4_3I.firstReturn_eq_sInf_level hpath.2 hfr
    rw [← hβ]
    refine ⟨hinf, hleast, hgreatest, hgreatest.1, Or.inr ?_⟩
    intro r hr
    rw [min_eq_left hfr.1.le, max_eq_right hfr.1.le]
    exact ⟨hleast.2 hr, hgreatest.2 hr⟩

end StableLaminations.Proofs.Numbered.Proposition4_4

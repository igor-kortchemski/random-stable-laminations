module

public import StableLaminations.Proofs.Numbered.Proposition2_12
public import BGW.Laminations.CadlagApproximationAux

/-!
# Proof of `StableLaminations.proposition_2_14`

Approximation of a continuous-start first return by a jump-start return in small windows at
both endpoints, using the library's deterministic approximation lemma and Proposition 2.10.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_14

noncomputable section

open Proposition2_12

/-- **Proposition 2.14.** -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ s t : unitInterval, s < t → Z s = Z t →
      (∀ r ∈ Set.Ioo s t, Z s < Z r) → ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - s) / 2 →
        ∃ s' t' : unitInterval, (s : ℝ) ≤ s' ∧ (s' : ℝ) ≤ s + ε ∧ (t : ℝ) - ε ≤ t' ∧ t' ≤ t ∧
          0 < pathJump Z s' ∧
          t' = sInf {u : unitInterval | s' ≤ u ∧ Z u = Function.leftLim Z s'} := by
  filter_upwards [levyExcLaw_endpoints_pos ⟨hθ.1, hθ.2.le⟩,
    ae_stableLaminationRegularity_levyExcLaw hθ,
    ae_leftLim_le_levyExcLaw ⟨hθ.1, hθ.2.le⟩] with Z hend hreg hjump
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := hend
  obtain ⟨hdense, _, hafter, hbefore, hlocal⟩ := hreg
  have hZ : IsCodingPath Z := ⟨hZ0, hZ1, hjump, hZpos⟩
  intro s t hst heq hopen ε hε hεhalf
  have hsEq : Function.leftLim Z s = Z s := by
    apply le_antisymm (hjump s)
    by_contra! hlt
    have hjpos : 0 < pathJump Z s := sub_pos.mpr hlt
    have hs0 : 0 < s := pos_of_pathJump_pos Z hjpos
    obtain ⟨a, hsa, hat⟩ := exists_between hst
    obtain ⟨r, hr, hZr⟩ := exists_lt_value_of_dropsAfter Z hafter hs0 hsa hjpos
    exact (not_lt_of_ge (hopen r ⟨hr.1, hr.2.trans hat⟩).le) hZr
  have hfr : IsFirstReturn Z s t := (isFirstReturn_iff Z hjump).mpr
    ⟨hst, by rw [← heq, hsEq], fun r hr => by rw [hsEq]; exact hopen r hr⟩
  let a : unitInterval := ⟨(s : ℝ) + ε, by
    constructor
    · linarith [s.property.1]
    · linarith [s.property.2, t.property.2]⟩
  let b : unitInterval := ⟨(t : ℝ) - ε, by
    constructor
    · linarith [s.property.1]
    · linarith [t.property.2]⟩
  have hsa : s < a := by
    change (s : ℝ) < (s : ℝ) + ε
    linarith
  have hab : a ≤ b := by
    change (s : ℝ) + ε ≤ (t : ℝ) - ε
    linarith
  have hbt : b < t := by
    change (t : ℝ) - ε < (t : ℝ)
    linarith
  obtain ⟨p, hp, q, hq, hpjump, hpq⟩ := exists_jump_return_near Z hZ1 hZpos hjump
    hdense hafter hbefore hlocal hsa hab hbt hsEq hfr
  change 0 < pathJump Z p at hpjump
  refine ⟨p, q, ?_, ?_, hq.1, hq.2, hpjump, ?_⟩
  · exact_mod_cast hp.1.le
  · have hp' : (p : ℝ) < (s : ℝ) + ε := hp.2
    exact hp'.le
  · exact ((jumpReturnPairs_iff Z hZ).mpr ⟨hpjump, hpq⟩).2.2

end

end StableLaminations.Proofs.Numbered.Proposition2_14


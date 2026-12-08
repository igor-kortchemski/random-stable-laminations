module

public import StableLaminations.Defs

/-!
# Proof of Theorem 4.5

Helper declarations for the proof of Theorem 4.5. The statement itself is frozen in
`StableLaminations.Statements` (`StableLaminations.theorem_4_5`), whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations.Proofs.Theorem4_5

/-- **Theorem 4.5.** Almost surely the relations `≃` of `X^exc` and `≈` of `H^exc` coincide;
in particular `L(X^exc) = L(H^exc)`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      cadlagChordRelation p.1 = heightChordRelation p.2 ∧
        cadlagCompacts p.1 = codedCompactsOfRelation (heightChordRelation p.2) := by
  filter_upwards [BGW.Laminations.ae_cadlagChordRelation_eq_heightChordRelation hθ] with p hp
  exact ⟨hp, by rw [cadlagCompacts, hp]⟩

end StableLaminations.Proofs.Theorem4_5

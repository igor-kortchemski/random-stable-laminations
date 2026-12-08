module

public import StableLaminations.Proofs.Numbered.Proposition2_12

/-!
# Proof of `StableLaminations.definition_2_13`

The jump-generated chord relation is the symmetrization of the equality-return pairs of
Proposition 2.12, with the diagonal adjoined.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition2_13

noncomputable section

open Proposition2_12

/-- **Definition 2.13.** -/
theorem main (Z : D 1 ℝ) (hZ : IsCodingPath Z) :
    jumpCadlagChordRelation Z =
      {p | p.1 = p.2} ∪ jumpReturnPairs Z ∪ Prod.swap ⁻¹' jumpReturnPairs Z := by
  ext ⟨s, t⟩
  simp only [jumpCadlagChordRelation, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage]
  change (s = t ∨ (0 < pathJump Z s ∧ IsFirstReturn Z s t) ∨
    (0 < pathJump Z t ∧ IsFirstReturn Z t s)) ↔
    ((s = t ∨ (s, t) ∈ jumpReturnPairs Z) ∨ (t, s) ∈ jumpReturnPairs Z)
  constructor
  · rintro (rfl | hst | hts)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ((jumpReturnPairs_iff Z hZ).mpr hst))
    · exact Or.inr ((jumpReturnPairs_iff Z hZ).mpr hts)
  · rintro ((rfl | hst) | hts)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((jumpReturnPairs_iff Z hZ).mp hst))
    · exact Or.inr (Or.inr ((jumpReturnPairs_iff Z hZ).mp hts))

end

end StableLaminations.Proofs.Numbered.Definition2_13


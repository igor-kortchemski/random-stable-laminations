module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.BrownianCompacts

/-!
# Proof of `StableLaminations.definition_2_4`

The measurable Brownian path section supplies a continuous representative almost surely. On that
representative, the minimum relation agrees with the library's continuous chord relation.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition2_4

/-- Definition 2.4: a continuous version and its minimum chord relation at the Brownian endpoint. -/
theorem main :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      ∃ e : C(unitInterval, ℝ), (∀ s, e s = Z s) ∧
        minimalityChordRelation Z = continuousChordRelation e := by
  obtain ⟨g, -, -, h⟩ := ConditionedDissection.exists_brownian_path_section
  filter_upwards [h] with Z hZ
  obtain ⟨heq, hreg, hloop, hmin⟩ := hZ
  let e := Real.sqrt 2 • g Z
  refine ⟨e, ?_, ?_⟩
  · intro s
    rw [heq]
    rfl
  · rw [heq]
    exact Proofs.BrownianCompacts.minimalityChordRelation_ofContinuous e

end StableLaminations.Proofs.Numbered.Definition2_4

module

public import StableLaminations.DefsAux
public import BGW.Laminations.Cadlag

/-!
# Proof of `StableLaminations.remark_2_8`

The ordered first-return characterization in the library gives both conclusions directly.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Remark2_8

/-- Remark 2.8: values and strict lower bounds along an ordered first-return chord. -/
theorem main (Z : D 1 ℝ) (hZ : IsCodingPath Z) {s t : unitInterval}
    (hst : (s, t) ∈ cadlagChordRelation Z) (hlt : s < t) :
    Z t = Function.leftLim Z s ∧ ∀ r ∈ Set.Ioo s t, Function.leftLim Z s < Z r := by
  rcases hst with h | h | h
  · exact (hlt.ne h).elim
  · exact ((BGW.Laminations.isFirstReturn_iff Z hZ.2.2.1).1 h).2
  · exact ((BGW.Laminations.isFirstReturn_iff Z hZ.2.2.1).1 h).1.asymm hlt |>.elim

end StableLaminations.Proofs.Numbered.Remark2_8

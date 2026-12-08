module

public import StableLaminations.DefsAux
public import BGW.StableTrees.StableExcursionPathRegularity

/-!
# Proof of `StableLaminations.proposition_2_10`

The regularity package (H0)--(H4) is already established for the normalized stable excursion in
the library.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_10

/-- Proposition 2.10: almost sure (H0)--(H4) regularity of the normalized stable excursion. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      DenseJumpTimes Z ∧ DistinctIntervalMinima Z ∧ DropsAfterPositiveJump Z ∧
        DropsBeforePositiveJump Z ∧ JumpsBeforeLocalMinimum Z := by
  exact BGW.Laminations.ae_stableLaminationRegularity_levyExcLaw hθ

end StableLaminations.Proofs.Numbered.Proposition2_10

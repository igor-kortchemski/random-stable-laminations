module

public import StableLaminations.Proofs.Numbered.Proposition2_9
public import BGW.StableTrees.StableExcursionPathRegularity

/-!
# Proof of `StableLaminations.definition_2_11`

Almost every normalized stable excursion has the endpoint and regularity properties needed by
Proposition 2.9.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition2_11

/-- **Definition 2.11** (the `θ`-stable lamination). For `1 < θ < 2`, almost surely
`L(X^exc) = ⋃_{s ≃ t} [e^{-2iπs}, e^{-2iπt}]` is the compact `cadlagCompacts X^exc`, a geodesic
lamination; its law is `(levyExcLaw θ).map cadlagCompacts`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) ∧
        IsGeodesicLamination (cadlagCompacts Z) := by
  filter_upwards [levyExcLaw_endpoints_pos ⟨hθ.1, hθ.2.le⟩,
    ae_leftLim_le_levyExcLaw ⟨hθ.1, hθ.2.le⟩,
    ae_stableLaminationRegularity_levyExcLaw hθ] with Z hEnd hjump hreg
  obtain ⟨hZ0, hpos, hZ1, _⟩ := hEnd
  obtain ⟨_, h1, h2, h3, h4⟩ := hreg
  have h := Proposition2_9.main Z ⟨hZ0, hZ1, hjump, hpos⟩ h1 h2 h3 h4
  exact ⟨h.1, h.2.1⟩

end StableLaminations.Proofs.Numbered.Definition2_11

module

public import StableLaminations.Defs

/-!
# Proof of Theorem 5.1 (dimension of the lamination)

Helper declarations for the proof of Theorem 5.1 (dimension of the lamination). The statement itself is frozen in
`StableLaminations.Statements` (`StableLaminations.theorem_5_1_lamination`), whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations.Proofs.Theorem5_1Lamination

/-- **Theorem 5.1**, lamination: `dim L(X^exc) = 2 - 1/θ`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (toPlane (cadlagCompacts Z)) = ENNReal.ofReal (2 - 1 / θ) := by
  have hmeas : AEMeasurable cadlagCompacts (levyExcLaw θ : Measure (D 1 ℝ)) := by
    rcases hθ.2.eq_or_lt with htwo | htwo
    · subst θ
      exact aemeasurable_cadlagCompacts_levyExcLaw_two
    · exact aemeasurable_cadlagCompacts_levyExcLaw ⟨hθ.1, htwo⟩
  have hdim : ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH ((cadlagCompacts Z : NonemptyCompacts ClosedDisk) : Set ClosedDisk) =
        ENNReal.ofReal (2 - 1 / θ) := by
    apply ae_of_ae_map hmeas (p := fun L : NonemptyCompacts ClosedDisk =>
      dimH (L : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / θ))
    exact ae_stableLamination_dimH hθ
  filter_upwards [hdim] with Z hZ
  rw [toPlane, (isometry_subtype_coe (s := Metric.closedBall (0 : ℂ) 1)).dimH_image]
  exact hZ

end StableLaminations.Proofs.Theorem5_1Lamination

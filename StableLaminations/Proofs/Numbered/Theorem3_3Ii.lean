module

public import StableLaminations.DefsAux
public import BGW.Laminations.ConditionedLeafClock
public import BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
public import BGW.StableTrees.LeafConditioning.LeafLimits.Amplitude

/-!
# Proof of `StableLaminations.theorem_3_3_ii`

Helper declarations for the proof of `StableLaminations.theorem_3_3_ii`. The statement itself is frozen in
`StableLaminations.StatementsAux`, whose proof refers to the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Theorem3_3Ii

noncomputable section

/-- A stable-domain hypothesis supplies an everywhere positive, divergent, stably attracting
norming sequence. -/
theorem exists_positive_stable_norming {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 < B k) ∧ Tendsto B atTop atTop ∧
      IsRealStableAttracted (realOffspringStepLaw μ) θ B := by
  obtain ⟨a, ha⟩ := hH.2
  obtain ⟨B, hBpos, -, hB⟩ :=
    LeafLimits.LeafLukasiewiczLaw.exists_positive_norming ha.isRealStableAttracted
  exact ⟨B, hBpos, hB.tendsto_norming_atTop, hB⟩

/-- On finite trees, the library's totalized rescaled Łukasiewicz coding is the step path of the
ordinary plane-tree increment word. -/
theorem map_rescaledLuka_eq_map_stepPath {μ : PMF ℕ} {B : ℕ → ℝ} {n : ℕ}
    (hadm : LeafAdmissible μ n) :
    (leafTreeLaw μ n).map (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      (leafTreeLaw μ n).map
        (fun τ => stepPath (toPlaneTree τ).increments (B (toPlaneTree τ).size)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [ae_leafTreeLaw_finite_le_treeSize hadm] with τ hτ
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).2 hτ.1
  rw [toPlaneTree_toLocallyFinite, ← treeSize_toLocallyFinite t,
    rescaledLuka_eq_stepPath _ t.finiteVertices_toLocallyFinite, treeIncrements_toLocallyFinite]

/-- **Theorem 3.3 (ii)**. -/
theorem main {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 < B k) ∧ Tendsto B atTop atTop ∧
      ∀ q : ℕ → ℕ, Tendsto q atTop atTop → (∀ k, LeafAdmissible μ (q k)) →
        Tendsto (fun k => (leafTreeLaw μ (q k)).map
            fun τ => stepPath (toPlaneTree τ).increments (B (toPlaneTree τ).size))
          atTop (𝓝 (levyExcLaw θ)) := by
  obtain ⟨B, hBpos, hBtop, hB⟩ := exists_positive_stable_norming hH
  refine ⟨B, hBpos, hBtop, ?_⟩
  intro q hq hadm
  obtain ⟨a, ha⟩ := hH.2
  apply (LeafLimitsGeneral.WalkLattice.tendsto_leafTreeLaw_rescaledLuka
    ha.critical ha.nondegenerate hB hq hadm).congr'
  filter_upwards [] with k
  exact map_rescaledLuka_eq_map_stepPath (hadm k)

end

end StableLaminations.Proofs.Numbered.Theorem3_3Ii

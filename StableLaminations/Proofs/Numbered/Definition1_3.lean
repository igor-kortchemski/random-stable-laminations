module

public import StableLaminations.DefsAux
public import BGW.LocallyFinite.Supercritical

/-!
# Proof of `StableLaminations.definition_1_3`

The constructed Bienaymé law is supported on finite trees in the subcritical and
nondegenerate critical cases, and the branching property determines it uniquely.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition1_3

/-- **Definition 1.3**, with finite trees represented by the range of `PlaneTree.toLocallyFinite`. -/
theorem main (ρ : PMF ℕ) (hmean : ∑' j : ℕ, (j : ℝ≥0∞) * ρ j ≤ 1) (h1 : ρ 1 < 1) :
    LocallyFinite.IsBienayme (LocallyFinite.bienaymeLaw ρ.toMeasure) ρ.toMeasure ∧
      LocallyFinite.bienaymeLaw ρ.toMeasure (Set.range PlaneTree.toLocallyFinite)ᶜ = 0 ∧
      ∀ P : Measure LocallyFinite.Tree, IsProbabilityMeasure P →
        P (Set.range PlaneTree.toLocallyFinite)ᶜ = 0 → LocallyFinite.IsBienayme P ρ.toMeasure →
          P = LocallyFinite.bienaymeLaw ρ.toMeasure := by
  have hmean' : ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂ρ.toMeasure ≤ 1 := by
    simpa only [lintegral_countable',
      PMF.toMeasure_apply_singleton ρ _ (measurableSet_singleton _)] using hmean
  have h1' : ρ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton ρ _ (measurableSet_singleton _)] using h1.ne
  have hfinite : LocallyFinite.bienaymeLaw ρ.toMeasure {T | LocallyFinite.FiniteVertices T} = 1 :=
    (LocallyFinite.bienaymeLaw_finiteVertices_eq_one_iff ρ.toMeasure).2 ⟨hmean', h1'⟩
  have hrange : Set.range PlaneTree.toLocallyFinite = {T | LocallyFinite.FiniteVertices T} := by
    ext T
    exact LocallyFinite.exists_toLocallyFinite_iff T
  refine ⟨LocallyFinite.isBienayme_bienaymeLaw ρ.toMeasure, ?_, ?_⟩
  · rw [hrange]
    exact (prob_compl_eq_zero_iff LocallyFinite.measurableSet_finiteVertices).2 hfinite
  · intro P hprob _ hbranch
    let _ : IsProbabilityMeasure P := hprob
    exact hbranch.eq_bienaymeLaw

end StableLaminations.Proofs.Numbered.Definition1_3

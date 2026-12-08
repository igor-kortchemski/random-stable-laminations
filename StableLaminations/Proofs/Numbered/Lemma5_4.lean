module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition5_3

/-!
# Proof of `StableLaminations.lemma_5_4`

The library's reversed-record transfer gives the excursion estimates. Their window formulation
is identified with `cadlagWindowInf`, and Proposition 5.3's covering bridge gives the upper
Minkowski dimension.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Lemma5_4

/-- The two formulations of the prerecord window condition agree. -/
private theorem prerecord_set_eq (Z : D 1 ℝ) (a : unitInterval) :
    {u : unitInterval | 0 < u ∧ u < a ∧ Function.leftLim Z u ≤ cadlagWindowInf Z u a} =
      {u : unitInterval | 0 < u ∧ u < a ∧
        ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r} := by
  ext u
  constructor
  · rintro ⟨hu0, hua, hu⟩
    refine ⟨hu0, hua, fun r hr => ?_⟩
    exact hu.trans (cadlagWindowInf_le Z ⟨hr.1, hr.2⟩)
  · rintro ⟨hu0, hua, hu⟩
    refine ⟨hu0, hua, le_cadlagWindowInf Z ⟨a, ⟨hua.le, le_rfl⟩⟩ ?_⟩
    exact fun r hr => hu r ⟨hr.1, hr.2⟩

/-- **Lemma 5.4.** Dimensions of the excursion prerecord set at positive jump times. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ a : unitInterval, 0 < a → a < 1 →
      0 < pathJump Z a →
      let F : Set ℝ := Subtype.val ''
        {u : unitInterval | 0 < u ∧ u < a ∧ Function.leftLim Z u ≤ cadlagWindowInf Z u a}
      dimH F = ENNReal.ofReal (1 - 1 / θ) ∧ upperMinkowskiDim F = ENNReal.ofReal (1 - 1 / θ) := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hrecip_lt : 1 / θ < 1 := (div_lt_iff₀ hθ0).mpr (by simpa using hθ.1)
  filter_upwards [RecordRangeDimensionAux.ae_excursion_preRecord_dimH_coveringExponent hθ'
    (ae_stableSupRecordRange_dimH hθ') (ae_stableSupRecordRange_coveringExponent hθ')] with Z hZ
  dsimp only at hZ
  intro a ha0 ha1 hjump
  dsimp only
  have hZa := hZ.1 a ha0 ha1 (by simpa only [pathJump] using hjump)
  rw [prerecord_set_eq Z a]
  exact Proposition5_3.dimensions_eq_of_hasCoveringExponent (sub_nonneg.mpr hrecip_lt.le)
    hZa.1 hZa.2

end StableLaminations.Proofs.Numbered.Lemma5_4

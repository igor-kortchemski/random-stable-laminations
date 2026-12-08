module

public import StableLaminations.Defs
public import BGW.Laminations.ConditionedDissectionBrownianAux

/-!
# Proof of the identification `L(X^exc) = L(e)` at `θ = 2`

Helper declarations for the proof of the identification `L(X^exc) = L(e)` at `θ = 2`. The
statement itself is frozen in `StableLaminations.Statements`
(`StableLaminations.brownian_compacts_ae`), whose proof refers to the declarations of this module.

Route. For a continuous path `f`, the minimum relation of Definition 2.4 read on the càdlàg path
`ofContinuous f` is the library's `continuousChordRelation f` (no hypothesis on `f`). For a
continuous loop with distinct local minima whose endpoint value is its global minimum, the library
identifies the first-return coding (Definition 2.7) with the continuous coding
(`cadlagCompacts_ofContinuous_of_regular`). Almost surely the normalized excursion of
`levyExcLaw 2` is such a path (`exists_brownian_path_section`).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations

namespace Proofs.BrownianCompacts

/-- A value of a continuous path at a time `u` of the unordered interval between `s` and `t` is
the minimum of the path on that interval iff it is a lower bound of the path there. -/
theorem eq_intervalMin_iff (f : C(unitInterval, ℝ)) {s t u : unitInterval}
    (hu : u ∈ Set.uIcc s t) :
    f u = BGW.ContinuumTrees.Coding.intervalMin f s t ↔ ∀ r ∈ Set.uIcc s t, f u ≤ f r := by
  constructor
  · intro h r hr
    rw [h]
    exact BGW.ContinuumTrees.Coding.intervalMin_le f s t hr
  · intro h
    exact le_antisymm (BGW.ContinuumTrees.Coding.le_intervalMin f s t h)
      (BGW.ContinuumTrees.Coding.intervalMin_le f s t hu)

/-- On a continuous path the minimum relation of Definition 2.4 is the library's continuous
minimality relation. No regularity of the path is needed. -/
theorem minimalityChordRelation_ofContinuous (f : C(unitInterval, ℝ)) :
    minimalityChordRelation (ofContinuous (T := 1) f) = continuousChordRelation f := by
  ext ⟨s, t⟩
  change (f s = f t ∧ ∀ r : unitInterval, min s t ≤ r → r ≤ max s t → f s ≤ f r) ↔
    (f (min s t) = f (max s t) ∧
      f (min s t) = BGW.ContinuumTrees.Coding.intervalMin f s t)
  rcases le_total s t with h | h
  · rw [min_eq_left h, max_eq_right h, eq_intervalMin_iff f Set.left_mem_uIcc,
      Set.uIcc_of_le h]
    simp only [Set.mem_Icc, and_imp]
  · rw [min_eq_right h, max_eq_left h, eq_intervalMin_iff f Set.right_mem_uIcc,
      Set.uIcc_of_ge h]
    simp only [Set.mem_Icc, and_imp]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.symm, fun r hr₁ hr₂ => h₁ ▸ h₂ r hr₁ hr₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.symm, fun r hr₁ hr₂ => h₁ ▸ h₂ r hr₁ hr₂⟩

/-- Pathwise form of the identification: on a continuous loop with distinct local minima whose
endpoint value is its global minimum, the first-return coding (Definition 2.7) and the minimum
coding (Definition 2.4) give the same compact set. -/
theorem cadlagCompacts_eq_brownianLamination_ofContinuous (f : C(unitInterval, ℝ))
    (hf : DistinctLocalMinima f) (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t) :
    cadlagCompacts (ofContinuous (T := 1) f) = brownianLamination (ofContinuous (T := 1) f) := by
  rw [cadlagCompacts_ofContinuous_of_regular f hf hloop hmin, continuousCompacts,
    brownianLamination, minimalityChordRelation_ofContinuous]

/-- At `θ = 2` the lamination `L(X^exc)` coded by first returns (Definition 2.7) is almost
surely the lamination `L(e)` coded by the minimum relation (Definition 2.4, Proposition 2.5). -/
theorem main :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)), cadlagCompacts Z = brownianLamination Z := by
  obtain ⟨g, -, -, h⟩ := ConditionedDissection.exists_brownian_path_section
  filter_upwards [h] with Z hZ
  obtain ⟨heq, hreg, hloop, hmin⟩ := hZ
  have key := cadlagCompacts_eq_brownianLamination_ofContinuous _ hreg.1 hloop hmin
  rwa [← heq] at key

end Proofs.BrownianCompacts

end StableLaminations

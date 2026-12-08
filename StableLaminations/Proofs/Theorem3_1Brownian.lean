module

public import StableLaminations.Proofs.Theorem3_1Stable
public import StableLaminations.Proofs.BrownianCompacts

/-!
# Proof of Theorem 3.1 (`θ = 2`)

Helper declarations for the proof of Theorem 3.1 (`θ = 2`). The statement itself is frozen in
`StableLaminations.Statements` (`StableLaminations.theorem_3_1_brownian`), whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open BGW.LocallyFinite hiding leafCountEvent
open scoped ENNReal

namespace StableLaminations

namespace Proofs.Theorem3_1Brownian

/-- Positive dissection mass implies leaf-admissibility in the geometric range. -/
private theorem leafAdmissible_of_positive_normalizer {μ : PMF ℕ} {n : ℕ}
    (hc : IsCritical μ) (hμ1 : μ 1 = 0) (hn : 2 ≤ n)
    (hZ : 0 < dissectionNormalizer μ n) : LeafAdmissible μ n := by
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hpos : 0 < leafOnlyNormalizer μ n :=
    (leafOnlyNormalizer_pos_iff_dissection μ (hc.apply_zero_ne_zero hne) hn).2 hZ
  change bienaymeLaw μ.toMeasure (BGW.LocallyFinite.leafCountEvent n) ≠ 0
  rw [BGW.LocallyFinite.bienaymeLaw_leafCountEvent μ hμ1]
  exact hpos.ne'

/-- The two codings of the Brownian triangulation give the same law. -/
private theorem brownianTriangulationLaw_eq_map_brownianLamination :
    brownianTriangulationLaw = (levyExcLaw 2).map brownianLamination := by
  have hmeas : AEMeasurable brownianLamination (levyExcLaw 2 : Measure (D 1 ℝ)) :=
    aemeasurable_cadlagCompacts_levyExcLaw_two.congr Proofs.BrownianCompacts.main
  rw [← stableLaminationLaw_two]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map cadlagCompacts (levyExcLaw 2 : Measure (D 1 ℝ)) =
    Measure.map brownianLamination (levyExcLaw 2 : Measure (D 1 ℝ))
  exact Measure.map_congr Proofs.BrownianCompacts.main

/-- **Theorem 3.1** (`θ = 2`). -/
theorem main {μ : PMF ℕ} (hH : HTheta μ 2) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hZ : ∀ k, 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => boltzmannDissectionLaw μ (q k) (hZ k)) atTop
      (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  obtain ⟨hμ1, B, hdomain⟩ := hH
  have hc : IsCritical μ := hdomain.critical
  have hB : IsRealStableAttracted (realOffspringStepLaw μ) 2 B :=
    hdomain.isRealStableAttracted
  have hev : ∀ᶠ k in atTop, 2 ≤ q k := hq.eventually (eventually_ge_atTop 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hn (k : ℕ) : 2 ≤ q (k + N) := hN _ (by omega)
  have hadm (k : ℕ) : LeafAdmissible μ (q (k + N)) :=
    leafAdmissible_of_positive_normalizer hc hμ1 (hn k) (hZ (k + N))
  have hlim := tendsto_leafConditionedDissectionLaw_brownian hc hμ1 hB
    (hq.comp (tendsto_add_atTop_nat N)) hadm
  rw [brownianTriangulationLaw_eq_map_brownianLamination] at hlim
  apply (tendsto_add_atTop_iff_nat
    (f := fun k => boltzmannDissectionLaw μ (q k) (hZ k)) N).mp
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  exact (Proofs.Theorem3_1Stable.boltzmannDissectionLaw_eq_leafConditioned
    (hn k) (hZ (k + N)) (hadm k) hμ1).symm

end Proofs.Theorem3_1Brownian

end StableLaminations

module

public import StableLaminations.Defs
public import StableLaminations.Proofs.HThetaFiniteVariance
public import StableLaminations.Proofs.HThetaTail
public import StableLaminations.Proofs.Theorem3_1Brownian
public import StableLaminations.Proofs.Theorem3_1Stable
public import StableLaminations.Proofs.Theorem4_5
public import StableLaminations.Proofs.BrownianCompacts
public import StableLaminations.Proofs.BrownianEndpoints
public import StableLaminations.Proofs.Theorem5_1Endpoints
public import StableLaminations.Proofs.Theorem5_1Lamination
public import StableLaminations.Proofs.Theorem5_1Faces

/-!
# Main statements of *Random stable laminations of the disk*

Declarations of Theorems 3.1, 4.5 and 5.1 of Kortchemski, *Random stable laminations of the
disk*, with the two cases of assumption `(H_θ)` and the two identifications at `θ = 2`, stated
with the definitions of `StableLaminations.Defs` and of the random-trees library (`bgw`).

The statements are frozen: each proof refers to the declarations of the matching module
`StableLaminations.Proofs.*`, where the proof is developed.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations

/-- The two cases of `(H_θ)` stated after its definition, finite variance (`θ = 2`): a critical
`μ` with `μ 1 = 0` and finite second moment satisfies `HTheta μ 2`. -/
theorem hTheta_of_finiteVariance {μ : PMF ℕ} (hμ1 : μ 1 = 0) (hc : IsCritical μ)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure) : HTheta μ 2 := by
  exact Proofs.HThetaFiniteVariance.main hμ1 hc hfin

/-- The two cases of `(H_θ)` stated after its definition, regularly varying tail: a critical `μ`
with `μ 1 = 0` and `P[X ≥ j] = j^{-θ} L(j)` for `j ≥ 1`, `L` slowly varying, satisfies
`HTheta μ θ`. -/
theorem hTheta_of_tail {μ : PMF ℕ} {θ : ℝ} (hμ1 : μ 1 = 0) (hc : IsCritical μ)
    (hθ : 1 < θ ∧ θ ≤ 2) {L : ℝ → ℝ} (hmeas : Measurable L) (hnn : ∀ x, 0 < x → 0 ≤ L x)
    (hL : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (htail : ∀ j : ℕ, 1 ≤ j → (μ.toMeasure (Set.Ici j)).toReal = (j : ℝ) ^ (-θ) * L j) :
    HTheta μ θ := by
  exact Proofs.HThetaTail.main hμ1 hc hθ hmeas hnn hL htail

/-- **Theorem 3.1** (`θ = 2`). -/
theorem theorem_3_1_brownian {μ : PMF ℕ} (hH : HTheta μ 2) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hZ : ∀ k, 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => boltzmannDissectionLaw μ (q k) (hZ k)) atTop
      (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  exact Proofs.Theorem3_1Brownian.main hH hq hZ

/-- **Theorem 3.1** (`1 < θ < 2`). -/
theorem theorem_3_1_stable {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hZ : ∀ k, 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => boltzmannDissectionLaw μ (q k) (hZ k)) atTop
      (𝓝 ((levyExcLaw θ).map cadlagCompacts)) := by
  exact Proofs.Theorem3_1Stable.main hθ hH hq hZ

/-- **Theorem 4.5.** Almost surely the relations `≃` of `X^exc` and `≈` of `H^exc` coincide;
in particular `L(X^exc) = L(H^exc)`. -/
theorem theorem_4_5 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      cadlagChordRelation p.1 = heightChordRelation p.2 ∧
        cadlagCompacts p.1 = codedCompactsOfRelation (heightChordRelation p.2) := by
  exact Proofs.Theorem4_5.main hθ

/-- At `θ = 2` the lamination `L(X^exc)` coded by first returns (Definition 2.7) is almost
surely the lamination `L(e)` coded by the minimum relation (Definition 2.4, Proposition 2.5). -/
theorem brownian_compacts_ae :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)), cadlagCompacts Z = brownianLamination Z := by
  exact Proofs.BrownianCompacts.main

/-- At `θ = 2` the endpoint sets coded by first returns and by the minimum relation agree almost
surely. -/
theorem brownian_codedEndpoints_ae :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      codedEndpoints (cadlagChordRelation Z) = codedEndpoints (minimalityChordRelation Z) := by
  exact Proofs.BrownianEndpoints.main

/-- **Theorem 5.1**, endpoints: `dim A = 1 - 1/θ`. -/
theorem theorem_5_1_endpoints {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (codedEndpoints (cadlagChordRelation Z)) = ENNReal.ofReal (1 - 1 / θ) := by
  exact Proofs.Theorem5_1Endpoints.main hθ

/-- **Theorem 5.1**, lamination: `dim L(X^exc) = 2 - 1/θ`. -/
theorem theorem_5_1_lamination {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (toPlane (cadlagCompacts Z)) = ENNReal.ofReal (2 - 1 / θ) := by
  exact Proofs.Theorem5_1Lamination.main hθ

/-- **Theorem 5.1**, faces (`1 < θ < 2`): a.s. every face `V` has
`dim (V̄ ∩ 𝕊¹) = 1/θ`. -/
theorem theorem_5_1_faces {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ V ∈ faces (toPlane (cadlagCompacts Z)),
      dimH (closure V ∩ Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (1 / θ) := by
  exact Proofs.Theorem5_1Faces.main hθ

end StableLaminations

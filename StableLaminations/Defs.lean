module

public import BGW.Combinatorics.Dissection.Law
public import BGW.Laminations.ConditionedDissection
public import BGW.Laminations.StableDimension
public import BGW.Laminations.StableHeightChordRelation
public import BGW.StableTrees.Attraction.StableDomainTail

/-!
# Definitions for *Random stable laminations of the disk*

Definitions used by the statements of Kortchemski, *Random stable laminations of the disk*,
on top of the random-trees library (`bgw`). Results are cited by the paper's numbers.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations

noncomputable section

/-! ## Section 1: Boltzmann dissections -/

/-- Assumption `(H_θ)`: with `μ 1 = 0`, the offspring law `μ` is critical and in the domain of
attraction of the `θ`-stable law, normalized as the Lévy process `X` of Section 2
(`E[exp(-λ X_1)] = exp(λ^θ)`). `StableDomain` bundles criticality, `μ 1 ≠ 1`, `1 < θ ≤ 2` and
the convergence of the centered walk `S_n / a_n` for some norming sequence `a`. -/
def HTheta (μ : PMF ℕ) (θ : ℝ) : Prop :=
  μ 1 = 0 ∧ ∃ a : ℕ → ℝ, StableDomain μ θ a

/-- The Boltzmann law `P^μ_n` on dissections of the polygon with `n + 1` vertices, with weight
`∏_faces μ_(deg f - 1)` normalized by `Z_n` (positive by `h`), seen as a law on compact
subsets of the closed unit disk. -/
def boltzmannDissectionLaw (μ : PMF ℕ) (n : ℕ) (h : 0 < dissectionNormalizer μ n) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  letI : MeasurableSpace (PolygonDissection n) := ⊤
  ProbabilityMeasure.map
    (⟨(dissectionPMF μ n h).toMeasure, inferInstance⟩ : ProbabilityMeasure (PolygonDissection n))
    polygonDissectionCompact

/-! ## Section 2: laminations coded by paths -/

/-- The relation `s ~ t` of the Brownian excursion `e` (Definition 2.4):
`e(s) = e(t) = min_[s ∧ t, s ∨ t] e`. -/
def minimalityChordRelation (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | Z p.1 = Z p.2 ∧ ∀ r : unitInterval, min p.1 p.2 ≤ r → r ≤ max p.1 p.2 → Z p.1 ≤ Z r}

/-- `L(e)`: the union of the chords `[e^{-2iπs}, e^{-2iπt}]` over `s ~ t` (closure taken). -/
def brownianLamination (Z : D 1 ℝ) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (minimalityChordRelation Z)

/-- The subset of `ℂ` underlying a compact subset of the closed disk. -/
def toPlane (K : NonemptyCompacts ClosedDisk) : Set ℂ :=
  Subtype.val '' (K : Set ClosedDisk)

/-- Endpoints of the chords contained in `L`: points `x` of the unit circle for which some
`y ≠ x` of the circle has `[x, y] ⊆ L`. -/
def chordEndpoints (L : Set ℂ) : Set ℂ :=
  {x | ‖x‖ = 1 ∧ ∃ y : ℂ, ‖y‖ = 1 ∧ y ≠ x ∧ segment ℝ x y ⊆ L}

/-- The set `A` of Theorem 5.1 for a chord relation `R` on boundary times: the points
`x = e^{-2iπs}` of the unit circle such that `s` is related by `R` to some `t` with
`e^{-2iπt} ≠ x`. With `R = cadlagChordRelation Z` this is "the set of all `x ∈ 𝕊¹` such that there
exists `y ∈ 𝕊¹` with `y ≠ x` and `x ≃ y`". -/
def codedEndpoints (R : Set (unitInterval × unitInterval)) : Set ℂ :=
  {x | ∃ s t : unitInterval, (s, t) ∈ R ∧ boundaryPoint s ≠ boundaryPoint t ∧
    x = (boundaryPoint s : ℂ)}

/-- Faces of `L`: the connected components of `D̄ \ L`. -/
def faces (L : Set ℂ) : Set (Set ℂ) :=
  {V | ∃ z ∈ Metric.closedBall (0 : ℂ) 1 \ L,
    V = connectedComponentIn (Metric.closedBall (0 : ℂ) 1 \ L) z}

end

end StableLaminations

module

public import StableLaminations.Defs
public import BGW.Combinatorics.Dissection.DualTree
public import BGW.LocallyFinite.Unique
public import BGW.Tree.LocallyFinite
public import BGW.Tree.Height
public import BGW.Laminations.TreeDissection
public import BGW.StableTrees.LeafConditioning.Coding.Defs
public import BGW.StableTrees.StraddlingHeight
public import BGW.StableTrees.HeightContinuityBasic
public import BGW.StableTrees.SupremumLocalTime
public import BGW.StableTrees.StableFirstPassagePath
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Basic.Real.ENatENNReal

/-!
# Auxiliary definitions for *Random stable laminations of the disk*

Definitions used by the statements of the numbered results of Kortchemski, *Random stable
laminations of the disk*, other than the main theorems (`StableLaminations.Statements`).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations

noncomputable section

/-- The vertex `e^{2iπk/m}` of the polygon `P_m` (the `m`-th roots of unity). -/
def polygonVertex (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))

/-- The union of the sides of `P_m`. -/
def polygonSides (m : ℕ) : Set ℂ :=
  ⋃ k ∈ Finset.range m, segment ℝ (polygonVertex m k) (polygonVertex m (k + 1))

/-- The pair `(a, b)` labels a diagonal of `P_m`: two distinct, non-adjacent vertices. -/
def IsDiagonalPair (m : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 + 1 < p.2 ∧ p.2 < m ∧ ¬ (p.1 = 0 ∧ p.2 + 1 = m)

/-- Definition 1.1, literally: `K` is a dissection of `P_m`, i.e. the union of the sides of `P_m`
and of a collection of diagonals that may intersect only at their endpoints. -/
def IsPolygonDissection (m : ℕ) (K : Set ℂ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, IsDiagonalPair m p) ∧
    (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' →
      segment ℝ (polygonVertex m p.1) (polygonVertex m p.2) ∩
          segment ℝ (polygonVertex m p'.1) (polygonVertex m p'.2) ⊆
        ({polygonVertex m p.1, polygonVertex m p.2} : Set ℂ) ∩
          {polygonVertex m p'.1, polygonVertex m p'.2}) ∧
    K = polygonSides m ∪ ⋃ p ∈ S, segment ℝ (polygonVertex m p.1) (polygonVertex m p.2)

/-- Definition 1.1, faces: the connected components of the complement of `K` inside the polygon
`P_m`. -/
def polygonFaces (m : ℕ) (K : Set ℂ) : Set (Set ℂ) :=
  let P := interior (convexHull ℝ (polygonVertex m '' Set.Iio m))
  {f | ∃ z ∈ P \ K, f = connectedComponentIn (P \ K) z}

/-- Definition 1.1, degree of a face `f` of `K`: the number of sides (segments of `K` joining two
distinct vertices of `P_m`) that surround `f`. -/
def polygonFaceDegree (m : ℕ) (K f : Set ℂ) : ℕ :=
  {e : Set ℂ | ∃ x ∈ polygonVertex m '' Set.Iio m, ∃ y ∈ polygonVertex m '' Set.Iio m,
    x ≠ y ∧ e = segment ℝ x y ∧ e ⊆ K ∩ closure f}.ncard

/-- Definition 1.2, literally: `τ` is a (finite rooted ordered) tree, a finite set of Ulam–Harris
labels containing the root `∅`, closed under taking the parent, such that every `u ∈ τ` has a number
`k_u(τ)` of children `u1, …, uk_u`. -/
def IsUlamTree (τ : Set (List ℕ)) : Prop :=
  τ.Finite ∧ [] ∈ τ ∧ (∀ u j, u ++ [j] ∈ τ → u ∈ τ) ∧
    ∀ u ∈ τ, ∃ k : ℕ, ∀ j : ℕ, u ++ [j] ∈ τ ↔ 1 ≤ j ∧ j ≤ k

/-- The set of Ulam–Harris labels (one-based) of the vertices of a plane tree. -/
def ulamTree (t : PlaneTree) : Set (List ℕ) :=
  {u | LocallyFinite.Present t.toLocallyFinite u}

/-- The Ulam–Harris label (one-based) of a zero-based plane-tree address. -/
def paperLabel (u : List ℕ) : List ℕ := u.map (· + 1)

/-- `Λ(i)`: the number of `j < i` with `Z_{j+1} - Z_j = -1` (Proposition 1.8). -/
def pathLeafCount (Z : ℕ → ℤ) (i : ℕ) : ℕ :=
  ((Finset.range i).filter fun j => Z (j + 1) - Z j = -1).card

/-- `s^i_j` of Proposition 1.8: `s^i_1 = s^i_{k_i+2} = i+1` and, for `1 ≤ m ≤ k_i`,
`s^i_{m+1} = inf {l ≥ i+1 : Z_l = Z_{i+1} - m}`, where `k_i = X_i + 1`. -/
def pathFaceIndex (Z : ℕ → ℤ) (i j : ℕ) : ℕ :=
  if j = 1 ∨ j = (Z (i + 1) - Z i).toNat + 3 then i + 1
  else sInf {l : ℕ | i + 1 ≤ l ∧ Z l = Z (i + 1) - ((j : ℤ) - 1)}

/-- The boundary point `exp(-2iπ Λ(l) / (Λ(ζ) + 1))`. -/
def pathVertex (Z : ℕ → ℤ) (ζ l : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
    (((pathLeafCount Z l : ℝ) / ((pathLeafCount Z ζ : ℝ) + 1) : ℝ) : ℂ))

/-- The set `D(Z)` of Proposition 1.8 (formula (5)): the union, over `i < ζ` with `X_i ≥ 1` and
`1 ≤ j ≤ k_i + 1`, of the chords `[pathVertex (s^i_j), pathVertex (s^i_{j+1})]`. -/
def pathDissection (Z : ℕ → ℤ) (ζ : ℕ) : Set ℂ :=
  ⋃ i ∈ {i : ℕ | i < ζ ∧ 1 ≤ Z (i + 1) - Z i},
    ⋃ j ∈ Set.Icc 1 ((Z (i + 1) - Z i).toNat + 2),
      segment ℝ (pathVertex Z ζ (pathFaceIndex Z i j)) (pathVertex Z ζ (pathFaceIndex Z i (j + 1)))

/-- `D(W(τ))`: the set of Proposition 1.8 for the Łukasiewicz path of `t`. -/
def lukasiewiczDissection (t : PlaneTree) : Set ℂ :=
  pathDissection t.lukasiewicz t.size

/-- The boundary point `e^{-2iπt}`. -/
def circlePoint (t : unitInterval) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))

/-- The union of the chords `[e^{-2iπs}, e^{-2iπt}]` over the pairs `(s, t)` of `E` (no closure). -/
def chordUnion (E : Set (unitInterval × unitInterval)) : Set ℂ :=
  ⋃ p ∈ E, segment ℝ (circlePoint p.1) (circlePoint p.2)

/-- The chord `[e^{-2iπs}, e^{-2iπt}]` of a pair of boundary times. -/
def paperLeaf (p : unitInterval × unitInterval) : Set ℂ :=
  segment ℝ (circlePoint p.1) (circlePoint p.2)

/-- The endpoints of the chord of a pair of boundary times. -/
def paperEnds (p : unitInterval × unitInterval) : Set ℂ :=
  {circlePoint p.1, circlePoint p.2}

/-- Two chords are noncrossing (Definition 2.2): equal, or meeting only at common endpoints. -/
def paperCompatible (p q : unitInterval × unitInterval) : Prop :=
  paperLeaf p = paperLeaf q ∨ paperLeaf p ∩ paperLeaf q ⊆ paperEnds p ∩ paperEnds q

/-- A maximal noncrossing family of chords: pairwise noncrossing, and every chord crossing none of
its chords is one of them (maximality of a lamination, Definition 2.2 and Proposition 2.5). -/
def IsMaximalPaperFamily (E : Set (unitInterval × unitInterval)) : Prop :=
  (∀ p ∈ E, ∀ q ∈ E, paperCompatible p q) ∧
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ E, paperCompatible p q) → ∃ q ∈ E, paperLeaf p = paperLeaf q

/-- The standing assumptions of Section 2.2 on a càdlàg `Z` on `[0,1]`: `Z_0 = Z_1 = 0`,
`ΔZ ≥ 0`, and `Z > 0` on `(0,1)`. -/
def IsCodingPath (Z : D 1 ℝ) : Prop :=
  Z 0 = 0 ∧ Z 1 = 0 ∧ (∀ t, Function.leftLim Z t ≤ Z t) ∧
    ∀ t : unitInterval, 0 < t → t < 1 → 0 < Z t

/-- The set `E_1` of Definition 2.13: pairs `α < β` with `ΔZ_α > 0` and
`β = inf {u ≥ α : Z_u = Z_{α-}}` (condition (i) of Proposition 2.12). -/
def jumpReturnPairs (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | p.1 < p.2 ∧ 0 < pathJump Z p.1 ∧
    p.2 = sInf {u : unitInterval | p.1 ≤ u ∧ Z u = Function.leftLim Z p.1}}

/-- `sup_{0 ≤ s ≤ 1} |Λ_t(⌊ζ(t) s⌋) / m - s|`, where `Λ_t(l)` is the number of leaves among the
first `l` vertices of `t` in lexicographic order (Theorem 3.3 (i), with `m = n`, and the coupling
of Section 3.2, with `m = n + 1`). -/
def leafClockDeviation (t : PlaneTree) (m : ℝ) : ℝ :=
  ⨆ s : unitInterval,
    |(((t.degrees.take ⌊(t.size : ℝ) * (s : ℝ)⌋₊).count 0 : ℕ) : ℝ) / m - (s : ℝ)|

/-- The coupling of Section 3.2 (Skorokhod representation of Theorem 3.3): on `(Ω, P)`, `T n` has
law `P_μ[· | λ = q n]`, `X` has law `P^exc`, and almost surely
`(sup_t |Λ(⌊ζ_n t⌋)/(q n + 1) - t|, X^n) → (0, X)`, with `X^n_t = W^n_{⌊ζ_n t⌋} / B_{ζ_n}`. -/
def IsLeafSkorokhodCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : PMF ℕ) (θ : ℝ)
    (q : ℕ → ℕ) (B : ℕ → ℝ) (T : ℕ → Ω → PlaneTree) (X : Ω → D 1 ℝ) : Prop :=
  (∀ n, Measure.map (fun ω => (T n ω).toLocallyFinite) P =
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree)) ∧
    Measure.map X P = (levyExcLaw θ : Measure (D 1 ℝ)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n => leafClockDeviation (T n ω) ((q n : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n => stepPath (T n ω).increments (B (T n ω).size)) atTop (𝓝 (X ω))

/-- The open half-plane `H^s_t` bounded by the line through `a` and `b` that does not contain `1`
(for `a ≠ b` on the unit circle, both different from `1`). -/
def halfPlaneAwayFromOne (a b : ℂ) : Set ℂ :=
  {z | (starRingEnd ℂ (b - a) * (z - a)).im * (starRingEnd ℂ (b - a) * (1 - a)).im < 0}

/-- The upper Minkowski (box) dimension: the infimum of the exponents `s ≥ 0` with
`N(A, ε) ε^s → 0` as `ε → 0`, where `N(A, ε)` is the least number of closed `ε`-balls covering `A`
(equivalently `limsup_{ε → 0} log N(A, ε) / log (1/ε)`). -/
def upperMinkowskiDim {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : Tendsto (fun ε : ℝ≥0 =>
      ENat.toENNReal (Metric.externalCoveringNumber ε A) * (ε : ℝ≥0∞) ^ (s : ℝ))
      (𝓝[>] 0) (𝓝 0)), (s : ℝ≥0∞)

end

end StableLaminations

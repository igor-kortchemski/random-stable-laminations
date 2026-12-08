module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition3_5

/-!
# Proof of `StableLaminations.lemma_3_8`

The full-sequence convergence of Proposition 3.5 identifies every compact Hausdorff limit of a
subsequence with `L(X^exc)`. The inclusion of Lemma 3.8 follows from that identification.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Lemma3_8

/-- **Lemma 3.8.** -/
theorem main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      K ⊆ Metric.closedBall 0 1 →
      Tendsto (fun k => Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K) atTop (𝓝 0) →
        K ⊆ chordUnion (cadlagChordRelation (X ω)) := by
  filter_upwards [Proposition3_5.eq_chordUnion hθ hH hq hadm hBpos hBtop hc] with ω hω
  intro φ hφ K hKn hKc _ hlim
  exact (hω φ hφ K hKn hKc hlim).ge

end StableLaminations.Proofs.Numbered.Lemma3_8

module

-- Mathlib modules only; none of them is re-exported by another one of the list.
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Order.Fin.InsertNth
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Probability.CDF
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Cadlag

/-!
# Theorems 3.1, 4.5 and 5.1 of *Random stable laminations of the disk*

This file restates, importing only Mathlib, the six main results of the Lean formalization of
I. Kortchemski, *Random stable laminations of the disk* (Ann. Probab. 42(2), 2014): Theorem 3.1
(for `θ = 2` and for `1 < θ < 2`), Theorem 4.5, and Theorem 5.1 (endpoints, lamination, faces),
together with every definition they reach. A checker compares this text mechanically with the
fully proved formalization, and readers can read it as the statement of what is proved.

Conventions.
* The boundary point of the disk at time `t ∈ [0,1]` is `exp(-2iπt)`.
* A lamination coded by a chord relation `R` on `[0,1]` is the closure of the union of the chords
  `[exp(-2iπs), exp(-2iπt)]` for `(s,t) ∈ R`, together with the degenerate chord at time `0`.
* Random laminations are laws on nonempty compact subsets of the closed unit disk, with the
  Hausdorff topology and its Borel σ-algebra; weak convergence refers to this topology.
* Paths live in the Skorokhod space `D` of càdlàg functions, with the J1 metric.
* Hypothesis `(H_θ)` of Section 1 reads: `μ 1 = 0` and `StableDomain μ θ a` for some norming
  sequence `a`. The latter says that `μ` is critical (`∑ j * μ j = 1`, which is the paper's
  `∑_{i ≥ 2} i μ_i = 1` since `μ 1 = 0`), non-degenerate, and that the centred random walk with
  step law `μ(· + 1)`, rescaled by `a n`, converges weakly to the `θ`-stable law `Y` with
  `E exp(-λ Y) = exp(λ^θ)`.
* The faces of a lamination are the connected components of the closed disk minus the lamination.

Holes. A `sorry` stands for a proof that is omitted in this statement-only file. It occurs for
the main results; for well-definedness facts used inside definitions (the `..._proof_N`
construction holes, which also include the auxiliary lemmas Lean generates for them); and, once,
for a definition: the metric structure `BGW.Skorokhod.instMetricSpace` on `D`, whose distance is
pinned to the J1 distance by `dist_eq_j1Dist`. Explicit instance arguments, local notations and
local spellings (`≤ᵣ`, `twoReal[...]`, `minU[...]`, and so on) only fix which instance path is
used; they change no value.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology Complex TopologicalSpace
open scoped ENNReal NNReal Topology Classical Sym2

universe u

-- Local spellings of order, numerals and field operations on `ℝ` through explicit instance paths.
-- They are only spellings: they change no value.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
local infix:50 " <ᵣ " => @LT.lt ℝ (@Preorder.toLT ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder))
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
local notation "invRField" => @Inv.inv ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv
local notation "mulRSemiring" => @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@MulZeroClass.toMul ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "zeroRField" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero)
local notation "zeroRSemiring" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  (@MulZeroClass.toZero ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "oneRField" => @OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ (@InvOneClass.toOne ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass))
local notation "divRField" => @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ (@DivInvMonoid.toDiv ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivInvMonoid))
local notation "coeNNSemiring" => @Subtype.val ℝ (fun x => @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder)) zeroRSemiring x)

-- The disk geometry below uses the normed-ring structure of `ℂ` coming from its normed field
-- structure; the statements use the one coming from `CommCStarAlgebra`, spelled by the notations
-- below. Both give the same metric; this is only a spelling and it changes no value.
attribute [-instance] CommCStarAlgebra.toNormedCommRing

local notation "complexPseudoMetricNF" => @SeminormedRing.toPseudoMetricSpace ℂ
  (@SeminormedCommRing.toSeminormedRing ℂ
    (@NormedCommRing.toSeminormedCommRing ℂ
      (@NormedField.toNormedCommRing ℂ Complex.instNormedField)))
local notation "complexPseudoMetricCStar" => @SeminormedRing.toPseudoMetricSpace ℂ
  (@SeminormedCommRing.toSeminormedRing ℂ
    (@NormedCommRing.toSeminormedCommRing ℂ
      (@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex)))
local notation "closedBallCStar" => @Metric.closedBall ℂ complexPseudoMetricCStar 0 1
local notation "sphereCStar" => @Metric.sphere ℂ complexPseudoMetricCStar 0 1
local notation "complexTopCStar" => @UniformSpace.toTopologicalSpace ℂ
  (@PseudoMetricSpace.toUniformSpace ℂ complexPseudoMetricCStar)
macro "twoComplex[" h:term "]" : term =>
  `(@OfNat.ofNat ℂ (nat_lit 2) (@instOfNatAtLeastTwo ℂ (nat_lit 2) Complex.instNatCast $h))
-- `min` and `max` on `unitInterval` through the `Subtype` instances, with the order arguments
-- given by the auxiliary lemmas named at each use. Only a spelling; it changes no value.
macro "minU[" h:term "]" : term =>
  `(@Min.min unitInterval (@Subtype.instMin ℝ Real.instMin $h fun x => x ∈ unitInterval))
macro "maxU[" h:term "]" : term =>
  `(@Max.max unitInterval (@Subtype.instMax ℝ Real.instMax $h fun x => x ∈ unitInterval))

namespace BGW.Skorokhod
end BGW.Skorokhod
namespace BGW.StableTrees
end BGW.StableTrees
open BGW BGW.Skorokhod BGW.StableTrees

/-! ## Skorokhod space -/

namespace BGW.Skorokhod
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
    toFun : Set.Icc (0 : ℝ) T → E
    isCadlag' : IsCadlag toFun

theorem instFunLikeDElemRealIccOfNat._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E]
    (f g : D T E), f.toFun = g.toFun → f = g := by sorry

variable {T : ℝ} {E : Type*}

instance instFunLikeDElemRealIccOfNat [TopologicalSpace E] : FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1 f g h
end BGW.Skorokhod
local notation "unitHorizons" => (fun n => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.instOne)))
local notation "paths[" T "]" => @BGW.Skorokhod.D T ℝ (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
abbrev BGW.Skorokhod.TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
noncomputable def BGW.Skorokhod.j1Dist.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : PseudoMetricSpace E] (f : D T E) (g : D T E) : ℝ :=
  ⨅ (σ : TimeChange T),
    max
      (⨆ (t : (↑(Icc (0 : ℝ) T) : Type)),
        |(↑((σ : (↑(Icc (0 : ℝ) T) : Type) → (↑(Icc (0 : ℝ) T) : Type)) t) : ℝ) - (↑t : ℝ)|)
      (⨆ (t : (↑(Icc (0 : ℝ) T) : Type)),
        dist ((f : (↑(Icc (0 : ℝ) T) : Type) → E) t)
          ((g : (↑(Icc (0 : ℝ) T) : Type) → E) ((σ : (↑(Icc (0 : ℝ) T) : Type) → (↑(Icc (0 : ℝ) T) : Type)) t)))
noncomputable def BGW.Skorokhod.instMetricSpace.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : MetricSpace E] → MetricSpace (D T E) :=
  fun {T} {E} [inst : MetricSpace E] => { dist := j1Dist, dist_self := by sorry, dist_comm := by sorry, dist_triangle := by sorry, eq_of_dist_eq_zero := by sorry }
attribute [instance, instance_reducible] BGW.Skorokhod.instMetricSpace
theorem BGW.Skorokhod.dist_eq_j1Dist {T : ℝ} {E : Type*} [MetricSpace E] (f g : D T E) : dist f g = j1Dist f g := by sorry -- Pins the metric of `instMetricSpace`, a definition hole, to the J1 distance.
noncomputable def BGW.Skorokhod.instMeasurableSpace.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : MetricSpace E] : MeasurableSpace (D T E) :=
  borel (D T E)
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpace
theorem BGW.Skorokhod.instBorelSpace.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : MetricSpace E], BorelSpace (D T E) := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
attribute [instance] BGW.Skorokhod.instBorelSpace

/-! ## Stable laws -/

theorem BGW.StableTrees.Scalar.stableDensity._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
noncomputable def BGW.StableTrees.Scalar.stableCF (α : ℝ) (θ : ℝ) : ℂ := cexp ((-((↑θ : ℂ) * I)) ^ (↑α : ℂ))
noncomputable def BGW.StableTrees.Scalar.stableDensity (α : ℝ) (x : ℝ) : ℝ :=
  (1 : ℝ) / (twoReal[BGW.StableTrees.Scalar.stableDensity._proof_1] * Real.pi) * (∫ (θ : ℝ), Scalar.stableCF α θ * cexp (-((↑θ : ℂ) * (↑x : ℂ) * I))).re
theorem BGW.StableTrees.stableLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableLaw._proof_1 : ∀ (θ : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) θ) (@LE.le Real
  Real.instLE θ (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat
  (nat_lit 0)))))))) → @IsProbabilityMeasure Real Real.measurableSpace (@Measure.withDensity Real (@MeasureSpace.toMeasurableSpace
  Real Real.measureSpace) (@volume Real Real.measureSpace) fun x => ENNReal.ofReal (Scalar.stableDensity θ x)) := by sorry
theorem BGW.StableTrees.stableLaw._proof_3 : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) := by sorry
noncomputable def BGW.StableTrees.stableLaw (θ : ℝ) : ProbabilityMeasure ℝ :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLaw._proof_2] then
    (⟨volume.withDensity fun (x : ℝ) => ENNReal.ofReal (Scalar.stableDensity θ x), stableLaw._proof_1 θ hθ⟩ :
      { μ : Measure ℝ // IsProbabilityMeasure μ })
  else (⟨Measure.dirac (0 : ℝ), stableLaw._proof_3⟩ : { μ : Measure ℝ // IsProbabilityMeasure μ })
noncomputable def BGW.StableTrees.stableLawAt (θ : ℝ) (t : ℝ) : ProbabilityMeasure ℝ := (stableLaw θ).map fun (x : ℝ) => t ^ ((1 : ℝ) / θ) * x
namespace BGW.StableTrees
structure IsStableLevyLaw (θ T : ℝ) (P : ProbabilityMeasure (D T ℝ)) : Prop where
    start : ∀ h : 0 ≤ T, ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), f ⟨0, le_rfl, h⟩ = 0
    increments : ∀ (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T),
    StrictMono t → (t 0 : ℝ) = 0 →
    Measure.map (fun f : D T ℝ => fun i : Fin k => f (t i.succ) - f (t i.castSucc))
      (P : Measure (D T ℝ)) =
      Measure.pi (fun i : Fin k =>
        (stableLawAt θ ((t i.succ : ℝ) - t i.castSucc) : Measure ℝ))
end BGW.StableTrees
theorem BGW.StableTrees.stableProcessLaw._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableProcessLaw._proof_2 : ∀ (θ T : ℝ), ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T → ∃ (P : ProbabilityMeasure (D T ℝ)), IsStableLevyLaw θ T P := by sorry
theorem BGW.Skorokhod.ofContinuous._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)),
  IsCadlag (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E) := by sorry
noncomputable def BGW.Skorokhod.ofContinuous.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)) : D T E :=
  { toFun := (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E), isCadlag' := ofContinuous._proof_1 f : D T E }
theorem BGW.StableTrees.stableProcessLaw._proof_3 : ∀ (T : ℝ), IsProbabilityMeasure (Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ)))) := by sorry
noncomputable def BGW.StableTrees.stableProcessLaw (θ : ℝ) (T : ℝ) : ProbabilityMeasure (D T ℝ) :=
  if h : ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T then Classical.choose (stableProcessLaw._proof_2 θ T h)
  else
    (⟨Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ))), stableProcessLaw._proof_3 T⟩ :
      { μ : Measure (D T ℝ) // IsProbabilityMeasure μ })

/-! ## Local paths and the local stable law -/

noncomputable def BGW.Skorokhod.DLoc : Type := { f : ℝ≥0 → ℝ // IsCadlag f }
attribute [reducible] BGW.Skorokhod.DLoc
noncomputable def BGW.Skorokhod.DLoc.eval (t : ℝ≥0) (f : DLoc) : ℝ := (↑f : ℝ≥0 → ℝ) t
noncomputable def BGW.Skorokhod.DLoc.instMeasurableSpace : MeasurableSpace DLoc :=
  @iSup (MeasurableSpace DLoc) NNReal (@ConditionallyCompletePartialOrderSup.toSupSet (MeasurableSpace DLoc)
    (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup (MeasurableSpace DLoc)
    (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder (MeasurableSpace DLoc)
    (@CompleteLattice.toConditionallyCompleteLattice (MeasurableSpace DLoc) (@MeasurableSpace.instCompleteLattice DLoc))))) fun t =>
    @MeasurableSpace.comap DLoc Real (DLoc.eval t) (@inferInstance (MeasurableSpace Real) Real.measurableSpace)
attribute [instance, instance_reducible] BGW.Skorokhod.DLoc.instMeasurableSpace
theorem BGW.Skorokhod.restrict._proof_2 : ∀ {T a : ℝ}, a ≤ T → ∀ (t : (↑(Icc (0 : ℝ) a) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T := by sorry
theorem BGW.Skorokhod.restrict._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
    (f : (↑(Icc (0 : ℝ) T) : Type) → E)
      (⟨(↑t : ℝ), (⟨t.property.left, LE.le.trans t.property.right haT⟩ : (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) T }) := by sorry
noncomputable def BGW.Skorokhod.restrict.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E) : D a E :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
      (f : (↑(Icc (0 : ℝ) T) : Type) → E) (⟨(↑t : ℝ), restrict._proof_2 haT t⟩ : { x : ℝ // x ∈ Icc (0 : ℝ) T }),
    isCadlag' := restrict._proof_1 haT f : D a E }
theorem BGW.Skorokhod.CompatiblePaths._proof_1 : ∀ (b : ℕ → ℝ), StrictMono b → ∀ (n : ℕ), b n ≤ᵣ b n.succ := by sorry
noncomputable def BGW.Skorokhod.CompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : Type :=
  { p : (n : ℕ) → D (b n) ℝ // ∀ (n : ℕ), Skorokhod.restrict (CompatiblePaths._proof_1 b hb n) (p (n + (1 : ℕ))) = p n }
attribute [reducible] BGW.Skorokhod.CompatiblePaths
theorem BGW.Skorokhod.strictMono_succHorizon : StrictMono fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ) := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.Skorokhod.instMeasurableSpaceCompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : MeasurableSpace (CompatiblePaths b hb) :=
  (inferInstance : MeasurableSpace (Subtype _))
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpaceCompatiblePaths
noncomputable def BGW.Skorokhod.CompatiblePaths.coord {b : ℕ → ℝ} {hb : StrictMono b} (n : ℕ) (p : CompatiblePaths b hb) : D (b n) ℝ :=
  (↑p : (n : ℕ) → D (b n) ℝ) n
theorem BGW.StableTrees.stableLocalLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableLocalLaw._proof_3 : ∀ (θ : ℝ),
  (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] →
    ∃ (x : ProbabilityMeasure (CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon)),
      ∀ (n : ℕ),
        Measure.map (CompatiblePaths.coord n)
            (↑x : Measure (CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon)) =
          (↑(stableProcessLaw θ ((↑n : ℝ) + (1 : ℝ))) : Measure (D ((↑n : ℝ) + (1 : ℝ)) ℝ)) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_3 : ∀ (n : ℕ), (↑n : ℝ) + (1 : ℝ) ≤ᵣ (↑n.succ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_2 : ∀ (T : ℝ≥0) (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_1 : ∀ (T : ℝ≥0) (f : DLoc),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
    (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), t.property.left⟩ : { r : ℝ // (0 : ℝ) ≤ r }) := by sorry
noncomputable def BGW.Skorokhod.DLoc.restrict (T : ℝ≥0) (f : DLoc) : D (↑T : ℝ) ℝ :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
      (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), DLoc.restrict._proof_2 T t⟩ : { r : ℝ // (0 : ℝ) ≤ r }),
    isCadlag' := DLoc.restrict._proof_1 T f : D (↑T : ℝ) ℝ }
theorem BGW.Skorokhod.DLoc.toCompatible._proof_1 : ∀ (n : ℕ), (0 : ℝ) ≤ (↑n : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_2 : ∀ (f : DLoc) (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict (unitHorizons (Nat.succ n)) Real
  (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (unitHorizons n)
  (CompatiblePaths._proof_1 unitHorizons strictMono_succHorizon n) ((fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le Real
  Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real
  Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
  (DLoc.toCompatible._proof_1 n)) f) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1)
  (instOfNatNat (nat_lit 1)))))) ((fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le Real Real.instLE (@OfNat.ofNat Real
  (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real
  Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (DLoc.toCompatible._proof_1 n)) f) n) := by sorry
noncomputable def BGW.Skorokhod.DLoc.toCompatible : DLoc → CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
  fun f => @Subtype.mk ((n : Nat) → paths[(unitHorizons n)]) (fun p => ∀ (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict
    (unitHorizons (Nat.succ n)) Real (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real
    Real.pseudoMetricSpace)) (unitHorizons n) (DLoc.toCompatible._proof_3 n) (p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (p n)) (fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le
    Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real
    Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (DLoc.toCompatible._proof_1 n)) f) (DLoc.toCompatible._proof_2 f)
theorem BGW.Skorokhod.DLoc.glue._proof_3 : ∀ (t : ℝ≥0), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (↑⌈(↑t : ℝ)⌉₊ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_1 : ∀ (t : ℝ≥0), (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊ := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_2 : ∀ (p : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon),
  IsCadlag fun (t : ℝ≥0) =>
    ((↑p : (n : ℕ) → D ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) n) ℝ) ⌈(↑t : ℝ)⌉₊ :
        (↑(Icc (0 : ℝ) ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊)) : Type) → ℝ)
      (⟨(↑t : ℝ),
          (⟨t.property, DLoc.glue._proof_1 t⟩ :
            (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊) }) := by sorry
noncomputable def BGW.Skorokhod.DLoc.glue : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc :=
  fun p => @Subtype.mk (NNReal → Real) (fun f => @IsCadlag NNReal Real NNReal.instTopologicalSpace (@PartialOrder.toPreorder NNReal
    NNReal.instPartialOrder) (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
    f) (fun t => @DFunLike.coe (paths[(unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real
    Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t)))]) (@Elem Real (@Icc Real Real.instPreorder (@OfNat.ofNat
    Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder
    (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t))))) (fun x => Real)
    (@instFunLikeDElemRealIccOfNat (unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real
    Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t))) Real (@UniformSpace.toTopologicalSpace Real
    (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))) (@Subtype.val ((n : Nat) → paths[(unitHorizons n)]) (fun p => ∀
    (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict (unitHorizons (Nat.succ n)) Real (@UniformSpace.toTopologicalSpace
    Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (unitHorizons n) (DLoc.toCompatible._proof_3 n) (p
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (p n)) p
    (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder
    Real.instFloorRing) (NNReal.toReal t))) (@Subtype.mk Real (fun x => @Membership.mem Real (Set Real) (@Set.instMembership Real)
    (@Icc Real Real.instPreorder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (unitHorizons (@Nat.ceil Real
    Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal
    t)))) x) (NNReal.toReal t) (DLoc.glue._proof_3 t))) (DLoc.glue._proof_2 p)
theorem BGW.Skorokhod.DLoc.glue_toCompatible : ∀ (f : DLoc), DLoc.glue f.toCompatible = f := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
theorem BGW.Skorokhod.DLoc.toCompatible_glue : ∀ (p : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon), (DLoc.glue p).toCompatible = p := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_1 : Measurable
  (⇑{ toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
        right_inv := DLoc.toCompatible_glue :
        DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon } :
    DLoc → CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon) := by sorry
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_2 : Measurable
  (⇑{ toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
          right_inv := DLoc.toCompatible_glue :
          DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon }.symm :
    CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc) := by sorry
noncomputable def BGW.Skorokhod.DLoc.measurableEquivCompatible : DLoc ≃ᵐ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
  let __Equiv : DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
    { toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
      right_inv := DLoc.toCompatible_glue :
      DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon };
  { toEquiv := __Equiv, measurable_toFun := DLoc.measurableEquivCompatible._proof_1,
    measurable_invFun := DLoc.measurableEquivCompatible._proof_2 :
    DLoc ≃ᵐ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon }
theorem BGW.Skorokhod.DLoc.zero._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
noncomputable def BGW.Skorokhod.DLoc.zero : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), DLoc.zero._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.stableLocalLaw._proof_4 : IsProbabilityMeasure (Measure.dirac DLoc.zero) := by sorry
noncomputable def BGW.StableTrees.stableLocalLaw (θ : ℝ) : ProbabilityMeasure DLoc :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] then
    (Classical.choose (stableLocalLaw._proof_3 θ hθ)).map
      (⇑DLoc.measurableEquivCompatible.symm :
        CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc)
  else (⟨Measure.dirac DLoc.zero, stableLocalLaw._proof_4⟩ : { μ : Measure DLoc // IsProbabilityMeasure μ })

/-! ## Excursions, the Itô excursion measure and the normalized excursion -/

noncomputable def BGW.StableTrees.IsExcursionTag (p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)) : Prop :=
  (↑p.1 : ℝ≥0 → ℝ) (0 : ℝ≥0) = (0 : ℝ) ∧
    (∀ (t : ℝ≥0), (0 : ℝ) ≤ (↑p.1 : ℝ≥0 → ℝ) t) ∧ ∀ (t : ℝ≥0), (↑p.2 : ℝ≥0) ≤ t → (↑p.1 : ℝ≥0 → ℝ) t = (0 : ℝ)
noncomputable def BGW.StableTrees.Excursion : Type := { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p }
attribute [reducible] BGW.StableTrees.Excursion
noncomputable def BGW.StableTrees.instMeasurableSpaceExcursion : MeasurableSpace Excursion :=
  (inferInstance : MeasurableSpace {p : DLoc × Set.Ioi (0 : ℝ≥0) // IsExcursionTag p})
attribute [instance, instance_reducible] BGW.StableTrees.instMeasurableSpaceExcursion
theorem BGW.StableTrees.zeroLoc._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
noncomputable def BGW.StableTrees.zeroLoc : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), zeroLoc._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.junkExcursion._proof_2 : (1 : ℝ≥0) ∈ Ioi (0 : ℝ≥0) := by sorry
theorem BGW.StableTrees.junkExcursion._proof_1 : IsExcursionTag (zeroLoc, (⟨(1 : ℝ≥0), mem_Ioi.mpr (@one_pos NNReal NNReal.instZero NNReal.instOne NNReal.instPartialOrder
  (@FloorSemiring.instZeroLEOneClass NNReal NNReal.instSemiring NNReal.instPartialOrder NNReal.instFloorSemiring)
  (@NeZero.charZero_one NNReal (@AddCommMonoidWithOne.toAddMonoidWithOne NNReal (@NonAssocSemiring.toAddCommMonoidWithOne NNReal
  (@Semiring.toNonAssocSemiring NNReal NNReal.instSemiring))) (@FloorSemiring.instCharZero NNReal NNReal.instSemiring
  NNReal.instPartialOrder NNReal.instFloorSemiring)))⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry
noncomputable def BGW.StableTrees.junkExcursion : Excursion :=
  (⟨(zeroLoc, (⟨(1 : ℝ≥0), junkExcursion._proof_2⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })), junkExcursion._proof_1⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.toProbOrJunk._proof_1 : IsProbabilityMeasure (Measure.dirac junkExcursion) := by sorry
noncomputable def BGW.StableTrees.toProbOrJunk (μ : Measure Excursion) : ProbabilityMeasure Excursion :=
  if h : IsProbabilityMeasure μ then (⟨μ, h⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
  else (⟨Measure.dirac junkExcursion, toProbOrJunk._proof_1⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
theorem BGW.StableTrees.unitExcursionMeasure._proof_1 : @IsScalarTower ENNReal ENNReal ENNReal (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal
  ENNReal.instCommSemiring) (@Algebra.id ENNReal ENNReal.instCommSemiring)) (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
  (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) := by sorry
theorem BGW.StableTrees.isCadlag_scaleLoc : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc),
  IsCadlag fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal) := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.StableTrees.scaleLoc (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal), isCadlag_scaleLoc θ c f⟩ :
    { f : ℝ≥0 → ℝ // IsCadlag f })
noncomputable def BGW.StableTrees.Excursion.path (e : Excursion) : DLoc := (↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).1
noncomputable def BGW.StableTrees.Excursion.lifetime (e : Excursion) : ℝ≥0 := (↑(↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).2 : ℝ≥0)
theorem BGW.StableTrees.excursionScale._proof_1 : ∀ (c : Set.Ioi (0 : ℝ)) (e : Excursion), zeroRSemiring <ᵣ mulRSemiring (coeNNSemiring (Real.toNNReal c.val)) (coeNNSemiring e.lifetime) := by sorry
theorem BGW.StableTrees.Excursion.lifetime_pos : ∀ (e : Excursion), (0 : ℝ≥0) < e.lifetime := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
theorem BGW.StableTrees.isExcursionTag_scale : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion),
  IsExcursionTag
    (scaleLoc θ c e.path,
      (⟨(↑c : ℝ).toNNReal * e.lifetime, mul_pos (Real.toNNReal_pos.mpr c.property) (Excursion.lifetime_pos e)⟩ :
        { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.StableTrees.excursionScale (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion) : Excursion :=
  (⟨(scaleLoc θ c e.path,
        (⟨(↑c : ℝ).toNNReal * e.lifetime, excursionScale._proof_1 c e⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
      isExcursionTag_scale θ c e⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.normalizeExc._proof_1 : ∀ (e : Excursion), zeroRField <ᵣ invRField (↑e.lifetime : ℝ) := by sorry
noncomputable def BGW.StableTrees.normalizeExc (θ : ℝ) (e : Excursion) : Excursion :=
  excursionScale θ (⟨(↑e.lifetime : ℝ)⁻¹, normalizeExc._proof_1 e⟩ : { x : ℝ // x ∈ Ioi (0 : ℝ) }) e
noncomputable def BGW.Skorokhod.DLoc.strictPassageBelow (x : ℝ) (f : DLoc) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0), ⨅ (_ : (↑f : ℝ≥0 → ℝ) t < x), (↑t : WithTop ℝ≥0)
noncomputable def BGW.StableTrees.firstPassageBelow (x : ℝ≥0) (f : DLoc) : WithTop ℝ≥0 := DLoc.strictPassageBelow (-(↑x : ℝ)) f
noncomputable def BGW.StableTrees.passageTimeMinus (x : ℝ≥0) (f : DLoc) : ℝ≥0 :=
  WithTop.untopD (0 : ℝ≥0) (⨆ (y : (↑(Iio x) : Type)), firstPassageBelow (↑y : ℝ≥0) f)
noncomputable def BGW.StableTrees.passageTime (x : ℝ≥0) (f : DLoc) : ℝ≥0 := WithTop.untopD (0 : ℝ≥0) (firstPassageBelow x f)
noncomputable def BGW.StableTrees.passageJumpSet (f : DLoc) : Set ℝ≥0 := {x : ℝ≥0 | (0 : ℝ≥0) < x ∧ passageTimeMinus x f < passageTime x f}
noncomputable def BGW.StableTrees.cutValid (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Prop :=
  g < d ∧ (↑f : ℝ≥0 → ℝ) d = (↑f : ℝ≥0 → ℝ) g ∧ ∀ (t : ℝ≥0), g ≤ t → t ≤ d → (↑f : ℝ≥0 → ℝ) g ≤ (↑f : ℝ≥0 → ℝ) t
theorem BGW.StableTrees.isCadlag_stopLoc : ∀ (a : ℝ≥0) (f : DLoc), IsCadlag fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a) := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.StableTrees.stopLoc (a : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a), isCadlag_stopLoc a f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.Skorokhod.DLoc.shift._proof_2 : ∀ (s : ℝ≥0) (f : DLoc), IsCadlag fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s := by sorry
noncomputable def BGW.Skorokhod.DLoc.shift (s : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s, DLoc.shift._proof_2 s f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
noncomputable def BGW.StableTrees.cutPath (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : DLoc := stopLoc (d - g) (DLoc.shift g f)
theorem BGW.StableTrees.excursionCut._proof_1 : ∀ (g d : NNReal) (f : DLoc), cutValid g d f → @LT.lt NNReal (@Preorder.toLT NNReal (@PartialOrder.toPreorder NNReal
  NNReal.instPartialOrder)) (@OfNat.ofNat NNReal (nat_lit 0) (@Zero.toOfNat0 NNReal (@AddZero.toZero NNReal (@AddZeroClass.toAddZero
  NNReal (@AddMonoid.toAddZeroClass NNReal (@AddCommMonoid.toAddMonoid NNReal (@Semiring.toAddCommMonoid NNReal
  NNReal.instSemiring))))))) (@HSub.hSub NNReal NNReal NNReal (@instHSub NNReal NNReal.instSub) d g) := by sorry
theorem BGW.StableTrees.isExcursionTag_cutPath : ∀ {g d : ℝ≥0} {f : DLoc} (h : cutValid g d f),
  IsExcursionTag (cutPath g d f, (⟨d - g, tsub_pos_of_lt h.left⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.StableTrees.excursionCut (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Excursion :=
  if h : cutValid g d f then
    (⟨(cutPath g d f, (⟨d - g, excursionCut._proof_1 g d f h⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
        isExcursionTag_cutPath h⟩ :
      { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
  else junkExcursion
noncomputable def BGW.StableTrees.jumpExcursion (x : ℝ≥0) (f : DLoc) : Excursion := excursionCut (passageTimeMinus x f) (passageTime x f) f
noncomputable def BGW.StableTrees.excursionPointMeasure (f : DLoc) : Measure (ℝ≥0 × Excursion) :=
  if (passageJumpSet f).Countable then
    Measure.sum fun (x : (↑(passageJumpSet f) : Type)) => Measure.dirac ((↑x : ℝ≥0), jumpExcursion (↑x : ℝ≥0) f)
  else (0 : Measure (ℝ≥0 × Excursion))
noncomputable def BGW.StableTrees.excursionMeasure (θ : ℝ) : Measure Excursion :=
  (Measure.map
      (fun (f : DLoc) => Measure.map Prod.snd ((excursionPointMeasure f).restrict (Ioc (0 : ℝ≥0) (1 : ℝ≥0) ×ˢ univ)))
      (↑(stableLocalLaw θ) : Measure DLoc)).join
noncomputable def BGW.StableTrees.excursionTail (θ : ℝ) (a : ℝ) : Measure Excursion :=
  (excursionMeasure θ).restrict {e : Excursion | a < (↑e.lifetime : ℝ)}
noncomputable def BGW.StableTrees.unitExcursionMeasure : ℝ → Measure Excursion :=
  fun θ => @HSMul.hSMul ENNReal (@Measure Excursion instMeasurableSpaceExcursion) (@Measure Excursion instMeasurableSpaceExcursion)
    (@instHSMul ENNReal (@Measure Excursion instMeasurableSpaceExcursion) (@Measure.instSMul Excursion ENNReal
    instMeasurableSpaceExcursion (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
    (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) unitExcursionMeasure._proof_1)) (ENNReal.ofReal (Real.Gamma
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) θ)))) (@Measure.map Excursion Excursion instMeasurableSpaceExcursion
    instMeasurableSpaceExcursion (normalizeExc θ) (excursionTail θ (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))
noncomputable def BGW.StableTrees.unitExcursionLaw (θ : ℝ) : ProbabilityMeasure Excursion := toProbOrJunk (unitExcursionMeasure θ)
noncomputable def BGW.StableTrees.excursionRestrict (T : ℝ≥0) (e : Excursion) : D (↑T : ℝ) ℝ := DLoc.restrict T e.path
/-- Law of the normalized excursion `X^exc` of the spectrally positive `θ`-stable Lévy process
`X` with `E exp(-λ X_t) = exp(t λ^θ)`, as a random path in `D([0,1])`. -/
noncomputable def BGW.StableTrees.levyExcLaw (θ : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (unitExcursionLaw θ).map (excursionRestrict 1)

/-! ## The joint excursion and continuous-height law (Theorem 4.5) -/

namespace BGW.StableTrees

noncomputable def supRunning (f : DLoc) (t : ℝ≥0) : ℝ := ⨆ u : Set.Iic t, f.1 u

noncomputable def supReflected (f : DLoc) (t : ℝ≥0) : ℝ := supRunning f t - f.1 t

noncomputable def supOccupation (ε : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  ε⁻¹ * (volume {s : ℝ | 0 ≤ s ∧ s ≤ (t : ℝ) ∧ supReflected f s.toNNReal < ε}).toReal

def IsSupOccupationSeq (θ : ℝ) (ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 < ε k) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0,
      ∃ ℓ : ℝ, Tendsto (fun k => supOccupation (ε k) f t) atTop (𝓝 ℓ)

theorem exists_isSupOccupationSeq {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∃ ε : ℕ → ℝ, IsSupOccupationSeq θ ε := by sorry

open scoped Classical in
noncomputable def supEps (θ : ℝ) : ℕ → ℝ :=
  if h : 1 < θ ∧ θ ≤ 2 then Classical.choose (exists_isSupOccupationSeq h)
  else fun k => 1 / ((k : ℝ) + 1)

noncomputable def supLocalTime (θ : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  limsup (fun k => supOccupation (supEps θ k) f t) atTop

noncomputable def futureInf (f : DLoc) (t s : ℝ≥0) : ℝ := ⨅ u : Set.Icc (min s t) t, f.1 u

noncomputable def heightApprox (ε : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  ε⁻¹ * (volume {s : ℝ | 0 ≤ s ∧ s ≤ (t : ℝ) ∧
    f.1 s.toNNReal < futureInf f t s.toNNReal + ε}).toReal

noncomputable def reversedPath (t : ℝ≥0) (f : DLoc) : ℝ≥0 → ℝ :=
  fun u => f.1 t - Function.leftLim f.1 (t - min u t)

open scoped Classical in
noncomputable def reversedAt (t : ℝ≥0) (f : DLoc) : DLoc :=
  if h : IsCadlag (reversedPath t f) then ⟨reversedPath t f, h⟩ else DLoc.zero

noncomputable def height (θ : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  supLocalTime θ (reversedAt t f) t

def IsUniversalHeightSeq (θ : ℝ) (ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 < ε k) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
  (∀ q : ℚ, 0 ≤ q → ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
    Tendsto (fun k => heightApprox (ε k) f (q : ℝ).toNNReal) atTop
      (𝓝 (height θ f (q : ℝ).toNNReal))) ∧
  (∀ q : ℚ, 0 < q →
    ∀ᵐ e ∂((excursionMeasure θ).restrict {e : Excursion | (q : ℝ).toNNReal < e.lifetime}),
      ∃ L : ℝ, Tendsto (fun k => heightApprox (ε k) e.path (q : ℝ).toNNReal) atTop (𝓝 L)) ∧
  (∀ q : ℚ, 0 < q → q < 1 → ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
    ∃ L : ℝ, Tendsto (fun k => heightApprox (ε k) e.path (q : ℝ).toNNReal) atTop (𝓝 L)) ∧
  (∀ S : ℝ≥0, ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) (S : ℝ))),
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      Tendsto (fun k => heightApprox (ε k) f s.toNNReal) atTop (𝓝 (height θ f s.toNNReal))) ∧
  (∀ S : ℝ≥0, ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) (S : ℝ))),
    ∀ᵐ e ∂((excursionMeasure θ).restrict {e : Excursion | s.toNNReal < e.lifetime}),
      ∃ L : ℝ, Tendsto (fun k => heightApprox (ε k) e.path s.toNNReal) atTop (𝓝 L)) ∧
  (∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
    ∃ L : ℝ, Tendsto (fun k => heightApprox (ε k) e.path s.toNNReal) atTop (𝓝 L))

open scoped Classical in
noncomputable def heightEps (θ : ℝ) : ℕ → ℝ :=
  if h : ∃ ε : ℕ → ℝ, IsUniversalHeightSeq θ ε then Classical.choose h
  else fun k => 1 / ((k : ℝ) + 1)

noncomputable def heightUniv (θ : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  limsup (fun k => heightApprox (heightEps θ k) f t) atTop

-- Auxiliary fact `OuterMeasureClass` for the measure on `ℝ`, needed to write the almost-sure
-- quantifier `∀ᵐ s ∂volume.restrict _` with explicit instance arguments below. Only a spelling;
-- it changes no value.
theorem IsExcursionHeightVersion._proof_1 :
    @OuterMeasureClass (@Measure ℝ (@MeasureSpace.toMeasurableSpace ℝ Real.measureSpace)) ℝ
      (@Measure.instFunLike ℝ (@MeasureSpace.toMeasurableSpace ℝ Real.measureSpace)) := by sorry

def IsExcursionHeightVersion (θ : ℝ) (e : Excursion) (g : C(ℝ≥0, ℝ)) : Prop :=
  g 0 = 0 ∧ (∀ t : ℝ≥0, e.lifetime ≤ t → g t = 0) ∧
    Filter.Eventually (fun s : ℝ => g s.toNNReal = heightUniv θ e.path s.toNNReal)
      (@ae ℝ (@Measure ℝ (@MeasureSpace.toMeasurableSpace ℝ Real.measureSpace))
        (@Measure.instFunLike ℝ (@MeasureSpace.toMeasurableSpace ℝ Real.measureSpace))
        IsExcursionHeightVersion._proof_1 (volume.restrict (Set.Ioo (0 : ℝ) (e.lifetime : ℝ))))

/-- A continuous version `H^exc`, as a function on `[0, ∞)`, of the height process of the excursion
`e` (given by `IsExcursionHeightVersion`). -/
noncomputable def excursionHeight (θ : ℝ) (e : Excursion) : C(ℝ≥0, ℝ) :=
  if h : ∃ g : C(ℝ≥0, ℝ), IsExcursionHeightVersion θ e g then Classical.choose h else 0

noncomputable def heightRestrict (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) :=
  g.comp ⟨fun t => ⟨t.1, t.2.1⟩, continuous_subtype_val.subtype_mk fun t => t.2.1⟩

noncomputable def excursionPair (θ : ℝ) (T : ℝ≥0) (e : Excursion) :
    D (T : ℝ) ℝ × C(Set.Icc (0 : ℝ) T, ℝ) :=
  (excursionRestrict T e, heightRestrict T (excursionHeight θ e))

/-- Joint law of `(X^exc, H^exc)` (Section 4): the normalized excursion `X^exc` of the `θ`-stable
Lévy process, as a path in `D([0,1])`, and its continuous height process `H^exc`, a continuous
function on `[0,1]`. -/
noncomputable def excLaw (θ : ℝ) : ProbabilityMeasure (D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  (unitExcursionLaw θ).map (excursionPair θ 1)

/-- The normalized unit excursion measure has total mass one, so `unitExcursionLaw θ` is
`unitExcursionMeasure θ` itself and not the fallback Dirac mass of `toProbOrJunk`. -/
theorem isProbabilityMeasure_unitExcursionMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    IsProbabilityMeasure (unitExcursionMeasure θ) := by
  sorry

/-- The cutoff sequence `heightEps θ` used by `heightUniv` satisfies `IsUniversalHeightSeq`: the
occupation-time approximations `heightApprox` converge along it, at rational times and at almost
every time, under the stable law and the excursion laws. -/
theorem isUniversalHeightSeq_heightEps {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    IsUniversalHeightSeq θ (heightEps θ) := by
  sorry

/-- Almost surely under the normalized excursion law, the height process of the excursion has a
continuous version (`IsExcursionHeightVersion`); `excursionHeight` is then such a version. -/
theorem ae_exists_isExcursionHeightVersion_unit {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
      ∃ g : C(ℝ≥0, ℝ), IsExcursionHeightVersion θ e g := by
  sorry

/-- The pairing of an excursion with its continuous height process is measurable, so `excLaw` is
a genuine image measure. -/
theorem measurable_excursionPair (θ : ℝ) (T : ℝ≥0) : Measurable (excursionPair θ T) := by
  sorry

end BGW.StableTrees

noncomputable def BGW.ContinuumTrees.Coding.intervalMin
    (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)

namespace BGW.Laminations

theorem continuousChordRelation._proof_1 : @Std.MinEqOr ℝ Real.instMin := by sorry
theorem continuousChordRelation._proof_2 : @Std.MaxEqOr ℝ Real.instMax := by sorry

def continuousChordRelation (f : C(unitInterval, ℝ)) :
    Set (unitInterval × unitInterval) :=
  {p |
    f (minU[continuousChordRelation._proof_1] p.1 p.2) =
        f (maxU[continuousChordRelation._proof_2] p.1 p.2) ∧
      f (minU[continuousChordRelation._proof_1] p.1 p.2) =
        BGW.ContinuumTrees.Coding.intervalMin f p.1 p.2}

theorem heightChordRelation._proof_1 : @Std.MinEqOr ℝ Real.instMin := by sorry
theorem heightChordRelation._proof_2 : @Std.MaxEqOr ℝ Real.instMax := by sorry

/-- The relation `≈` of Section 4.3, for a continuous function `H` (to be taken equal to `H^exc`):
`s ≈ t` iff `s ∼ t` for the minimality relation of `H` and either `H r > H s` for every `r`
strictly between `s` and `t`, or `s` and `t` are the smallest and the largest points of their
`∼`-class. -/
def heightChordRelation (H : C(unitInterval, ℝ)) : Set (unitInterval × unitInterval) :=
  {p | p ∈ continuousChordRelation H ∧
    ((∀ r ∈ Ioo (minU[heightChordRelation._proof_1] p.1 p.2)
        (maxU[heightChordRelation._proof_2] p.1 p.2), H p.1 < H r) ∨
      (∀ r : unitInterval, (p.1, r) ∈ continuousChordRelation H →
        minU[heightChordRelation._proof_1] p.1 p.2 ≤ r ∧
          r ≤ maxU[heightChordRelation._proof_2] p.1 p.2))}

end BGW.Laminations

/-! ## Stable attraction of offspring walks -/

/-- The offspring distribution `μ` is critical: its mean `∑_j j μ_j` equals `1`. -/
def BGW.StableTrees.IsCritical (μ : PMF ℕ) : Prop := ∑' j : ℕ, (j : ℝ≥0∞) * μ j = 1

namespace BGW.StableTrees

noncomputable def stepLaw (μ : PMF ℕ) : Measure ℤ :=
  μ.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)

noncomputable def walkLaw (μ : PMF ℕ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | m + 1 => (walkLaw μ m).conv (stepLaw μ)

-- The Bochner integral on `ℝ` with an explicit normed-space instance. Only a spelling; it
-- changes no value.
local notation "intR" => @MeasureTheory.integral ℝ ℝ _ NormedField.toNormedSpace _

/-- `μ` is in the domain of attraction of the `α`-stable law, with norming sequence `a`: `μ` is
critical and non-degenerate (`μ 1 ≠ 1`), `1 < α ≤ 2`, `a` is nondecreasing and positive from
index `1` on, and the centred random walk with step law `μ(· + 1)` (`walkLaw μ n` is its law at
time `n`), rescaled by `a n`, converges weakly to a probability measure `ν` on `ℝ` with
`∫ exp(-λ y) dν(y) = exp(λ^α)` for all `λ > 0`, that is the spectrally positive `α`-stable law. -/
structure StableDomain (μ : PMF ℕ) (α : ℝ) (a : ℕ → ℝ) : Prop where
  critical : IsCritical μ
  nondegenerate : μ 1 ≠ 1
  alpha_mem : 1 < α ∧ α ≤ 2
  monotone : Monotone a
  pos : ∀ n : ℕ, 1 ≤ n → 0 < a n
  converges : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∀ lam : ℝ, 0 < lam → intR ν (fun y => Real.exp (-lam * y)) = Real.exp (lam ^ α)) ∧
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => intR ((walkLaw μ n).map (fun z : ℤ => (z : ℝ) / a n)) (fun x => f x))
        atTop (𝓝 (intR ν (fun x => f x)))

end BGW.StableTrees

/-! ## Disk geometry and path-coded laminations -/

namespace BGW.Laminations

abbrev ClosedDisk := @Metric.closedBall ℂ complexPseudoMetricNF 0 1

local notation "compactsCStar" => @NonemptyCompacts ClosedDisk
  (@instTopologicalSpaceSubtype ℂ (fun x : ℂ => x ∈ ClosedDisk)
    (@UniformSpace.toTopologicalSpace ℂ
      (@PseudoMetricSpace.toUniformSpace ℂ complexPseudoMetricCStar)))

noncomputable scoped instance instMeasurableSpaceLaminationCompacts :
    MeasurableSpace compactsCStar := borel _

scoped instance instBorelSpaceLaminationCompacts :
    BorelSpace compactsCStar := ⟨rfl⟩

noncomputable section

open scoped BGW.Laminations

theorem boundaryPoint._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem boundaryPoint._proof_1 : ∀ (t : unitInterval),
    Complex.exp (-2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) ∈ ClosedDisk := by sorry

noncomputable def boundaryPoint (t : unitInterval) : ClosedDisk :=
  ⟨Complex.exp (-twoComplex[boundaryPoint._proof_2] * Real.pi * Complex.I * ((t : ℝ) : ℂ)),
    boundaryPoint._proof_1 t⟩

noncomputable def chord (s t : unitInterval) : Set ClosedDisk :=
  {z | (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)}

noncomputable def codedSet (E : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  chord 0 0 ∪ ⋃ p ∈ E, chord p.1 p.2

noncomputable def codedCompactsOfRelation
    (E : Set (unitInterval × unitInterval)) : NonemptyCompacts ClosedDisk where
  carrier := closure (codedSet E)
  isCompact' := isClosed_closure.isCompact
  nonempty' := by
    apply Set.Nonempty.closure
    exact ⟨boundaryPoint 0, Or.inl (by simp [chord])⟩

end

end BGW.Laminations

/-- `s < t` and `t = inf {u > s : Z u ≤ Z (s-)}`, where `Z (s-)` is the left limit of `Z` at `s`
(Lean's left limit at `0` is `Z 0`, which equals the paper's `Z (0-) = 0` for excursions). -/
def BGW.Skorokhod.IsUnitFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  s < t ∧ (t : ℝ) = sInf (Subtype.val ''
    {u : unitInterval | s < u ∧ Z u ≤ Function.leftLim Z s})

namespace BGW.Laminations

abbrev IsFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  BGW.Skorokhod.IsUnitFirstReturn Z s t

/-- Definition 2.7: `s ≃ t` iff `s = t`, or `s < t` and `t = inf {u > s : Z u ≤ Z (s-)}`, or the
same with `s` and `t` exchanged. The left limit at `0` is Lean's, equal to `Z 0`, which is the
paper's `Z (0-) = 0` on excursions. -/
def cadlagChordRelation (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | p.1 = p.2 ∨ IsFirstReturn Z p.1 p.2 ∨ IsFirstReturn Z p.2 p.1}

/-- `L(Z)` of Definitions 2.7 and 2.11: the lamination coded by `cadlagChordRelation Z`. -/
noncomputable def cadlagCompacts (Z : D 1 ℝ) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (cadlagChordRelation Z)

end BGW.Laminations

/-! ## Finite polygon dissections -/

namespace BGW.Combinatorics.Dissection

open BGW.Laminations
open scoped Fin.NatCast

def boundarySide {n : ℕ} (i : Fin (n+1)) : Sym2 (Fin (n+1)) := s(i, i+1)

def IsBoundary {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop := ∃ i, e = boundarySide i

def IsDiagonal {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop := ¬e.IsDiag ∧ ¬IsBoundary e

def CyclicBetween {n : ℕ} (a b c : Fin (n+1)) : Prop :=
  0 < (b-a).val ∧ (b-a).val < (c-a).val

def Cross {n : ℕ} (e f : Sym2 (Fin (n+1))) : Prop :=
  ∃ a b c d : Fin (n+1), e = s(a,c) ∧ f = s(b,d) ∧
    CyclicBetween a b c ∧ CyclicBetween c d a

structure PolygonDissection (n : ℕ) where
  diagonals : Finset (Sym2 (Fin (n+1)))
  isDiagonal : ∀ e ∈ diagonals, IsDiagonal e
  noncrossing : ∀ e ∈ diagonals, ∀ f ∈ diagonals, ¬Cross e f

theorem PolygonDissection.ext {n : ℕ} (D D' : PolygonDissection n)
    (h : D.diagonals = D'.diagonals) : D = D' := by sorry

noncomputable def PolygonDissection.instFintype (n : ℕ) : Fintype (PolygonDissection n) :=
  Fintype.ofInjective PolygonDissection.diagonals fun _ _ h => PolygonDissection.ext _ _ h
attribute [instance] PolygonDissection.instFintype

def IsEdge {n : ℕ} (D : PolygonDissection n) (e : Sym2 (Fin (n+1))) : Prop :=
  IsBoundary e ∨ e ∈ D.diagonals

abbrev Dart (n : ℕ) := Fin (n+1) × Fin (n+1)

def IsDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Prop :=
  s(d.1,d.2) ∈ D.diagonals ∨ ∃ i, d = (i,i+1)

noncomputable def darts {n : ℕ} (D : PolygonDissection n) : Finset (Dart n) := by
  classical
  exact Finset.univ.filter (IsDart D)

noncomputable def nextVertex {n : ℕ} (D : PolygonDissection n) (v u : Fin (n+1)) : Fin (n+1) := by
  classical
  exact if h : {w | w ≠ u ∧ IsEdge D s(v,w)}.Nonempty then
    Function.argminOn (fun w : Fin (n+1) => (u-w).val) _ h
  else u

noncomputable def nextDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Dart n :=
  (d.2, nextVertex D d.2 d.1)

noncomputable def faceOf {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Finset (Dart n) :=
  (List.iterate (nextDart D) d (Fintype.card (Dart n))).toFinset

noncomputable def faces {n : ℕ} (D : PolygonDissection n) : Finset (Finset (Dart n)) :=
  (darts D).image (faceOf D)

def faceDegree {n : ℕ} (F : Finset (Dart n)) : ℕ := F.card

end BGW.Combinatorics.Dissection

namespace BGW.Laminations

open BGW.Combinatorics.Dissection

noncomputable def polygonVertexTime {n : ℕ} (i : Fin (n + 1)) : unitInterval :=
  ⟨(i.val : ℝ) / (n + 1), by positivity, by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast i.is_le.trans (Nat.le_succ n)⟩

def polygonDissectionRelation {n : ℕ} (D : PolygonDissection n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ i j : Fin (n + 1), IsEdge D s(i, j) ∧
    p = (polygonVertexTime i, polygonVertexTime j)}

noncomputable def polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    NonemptyCompacts ClosedDisk :=
  BGW.Laminations.codedCompactsOfRelation (polygonDissectionRelation D)

end BGW.Laminations

namespace BGW.Combinatorics.Dissection

noncomputable def dissectionWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (D : PolygonDissection n) : ℝ≥0∞ :=
  ∏ F ∈ faces D, w (faceDegree F - 1)

noncomputable def dissectionNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : PolygonDissection n, dissectionWeight w D

theorem dissectionWeight_ne_top (μ : PMF ℕ) {n : ℕ} (D : PolygonDissection n) :
    dissectionWeight μ D ≠ ∞ := by
  exact ENNReal.prod_ne_top (fun F _ => μ.apply_ne_top (faceDegree F - 1))

theorem dissectionNormalizer_ne_top (μ : PMF ℕ) (n : ℕ) :
    dissectionNormalizer μ n ≠ ∞ := by
  exact ENNReal.sum_ne_top.mpr (fun D _ => dissectionWeight_ne_top μ D)

end BGW.Combinatorics.Dissection

namespace BGW.Probability

noncomputable def weightedFinitePMF {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X :=
  PMF.normalize W (by rwa [tsum_fintype]) (by rwa [tsum_fintype])

end BGW.Probability

namespace BGW.Combinatorics.Dissection

noncomputable def weightedDissectionPMF (w : ℕ → ℝ≥0∞) (n : ℕ) (hpos : 0 < dissectionNormalizer w n)
    (htop : dissectionNormalizer w n ≠ ∞) : PMF (PolygonDissection n) :=
  BGW.Probability.weightedFinitePMF (dissectionWeight w) hpos.ne' htop

noncomputable def dissectionPMF (μ : PMF ℕ) (n : ℕ) (h : 0 < dissectionNormalizer μ n) :
    PMF (PolygonDissection n) :=
  weightedDissectionPMF μ n h (dissectionNormalizer_ne_top μ n)

end BGW.Combinatorics.Dissection

/-! ## Main statements -/

namespace StableLaminations

noncomputable section

open BGW.StableTrees BGW.Laminations BGW.Combinatorics.Dissection

/-- Hypothesis `(H_θ)` of Section 1: `μ 1 = 0` and `μ` satisfies `StableDomain μ θ a` for some
norming sequence `a`. -/
def HTheta (μ : PMF ℕ) (θ : ℝ) : Prop :=
  μ 1 = 0 ∧ ∃ a : ℕ → ℝ, StableDomain μ θ a

local notation "compactsCStar" => @NonemptyCompacts ClosedDisk
  (@instTopologicalSpaceSubtype ℂ (fun x : ℂ => x ∈ ClosedDisk)
    (@UniformSpace.toTopologicalSpace ℂ
      (@PseudoMetricSpace.toUniformSpace ℂ complexPseudoMetricCStar)))

/-- Boltzmann law on dissections of the `(n+1)`-gon, viewed as compact subsets of the closed
disk via `polygonDissectionCompact`. Sample a dissection `D` with probability `π(D) / Z_n`,
where `π(D)` is the product over its faces of `μ (d - 1)` for a face of degree `d` (number
of sides). The normalizer `Z_n = dissectionNormalizer μ n` is the sum of `π(D)` over all
dissections of the `(n+1)`-gon and is assumed positive. -/
def boltzmannDissectionLaw (μ : PMF ℕ) (n : ℕ) (h : 0 < dissectionNormalizer μ n) :
    ProbabilityMeasure compactsCStar :=
  letI : MeasurableSpace (PolygonDissection n) := ⊤
  ProbabilityMeasure.map
    (⟨(dissectionPMF μ n h).toMeasure, inferInstance⟩ : ProbabilityMeasure (PolygonDissection n))
    polygonDissectionCompact

theorem minimalityChordRelation._proof_1 : @Std.MinEqOr ℝ Real.instMin := by sorry
theorem minimalityChordRelation._proof_2 : @Std.MaxEqOr ℝ Real.instMax := by sorry

/-- Definition 2.4: `u ∼ v` iff `Z (u ∧ v) = Z (u ∨ v)` and this common value is the minimum of
`Z` on `[u ∧ v, u ∨ v]`, where `∧` and `∨` are `min` and `max`. -/
def minimalityChordRelation (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | Z p.1 = Z p.2 ∧ ∀ r : unitInterval, minU[minimalityChordRelation._proof_1] p.1 p.2 ≤ r →
    r ≤ maxU[minimalityChordRelation._proof_2] p.1 p.2 → Z p.1 ≤ Z r}

/-- `L(e)` of Proposition 2.5: the lamination coded by `minimalityChordRelation Z`, the closure of
the union of the corresponding chords and of the degenerate chord at time `0`. -/
def brownianLamination (Z : D 1 ℝ) : compactsCStar :=
  codedCompactsOfRelation (minimalityChordRelation Z)

/-- The lamination `K`, a compact subset of the closed disk, seen as a subset of `ℂ`. -/
def toPlane (K : compactsCStar) : Set ℂ := Subtype.val '' (K : Set ClosedDisk)

/-- The set `A` defined after Remark 5.2: the points `exp(-2iπs)` of the circle such that `s ≃ t`
for some `t` with `exp(-2iπt) ≠ exp(-2iπs)`, where `R` plays the role of `≃`. -/
def codedEndpoints (R : Set (unitInterval × unitInterval)) : Set ℂ :=
  {x | ∃ s t : unitInterval, (s, t) ∈ R ∧ boundaryPoint s ≠ boundaryPoint t ∧
    x = (boundaryPoint s : ℂ)}

/-- The faces of the lamination `L ⊆ ℂ`: the connected components of the closed unit disk minus
`L`. -/
def faces (L : Set ℂ) : Set (Set ℂ) :=
  {V | ∃ z ∈ closedBallCStar \ L,
    V = @connectedComponentIn ℂ complexTopCStar (closedBallCStar \ L) z}

/-- **Theorem 3.1** (`θ = 2`). Let `μ` satisfy `(H_2)` and let `q_k → ∞`. At size `n = q_k`,
sample a dissection `D` of the `(n+1)`-gon with probability `π(D) / Z_n`, where `π(D)` is
the product over its faces of `μ (d - 1)` for a face with `d` sides. Here
`Z_n = dissectionNormalizer μ n` is the sum of these product weights over all dissections
of the `(n+1)`-gon and is assumed positive at each sampled size. The resulting lamination
laws converge weakly in the Hausdorff topology to the law of the Brownian triangulation
`L(e)`, the image of `levyExcLaw 2` under `brownianLamination`. -/
theorem theorem_3_1_brownian {μ : PMF ℕ} (hH : HTheta μ 2) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hZ : ∀ k, 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => boltzmannDissectionLaw μ (q k) (hZ k)) atTop
      (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  sorry

/-- **Theorem 3.1** (`1 < θ < 2`). Let `μ` satisfy `(H_θ)` and let `q_k → ∞`. At size `n = q_k`,
sample a dissection `D` of the `(n+1)`-gon with probability `π(D) / Z_n`, where `π(D)` is
the product over its faces of `μ (d - 1)` for a face with `d` sides. Here
`Z_n = dissectionNormalizer μ n` is the sum of these product weights over all dissections
of the `(n+1)`-gon and is assumed positive at each sampled size. The resulting lamination
laws converge weakly in the Hausdorff topology to the law of `L(X^exc)`, the image of the
normalized `θ`-stable excursion law `levyExcLaw θ` under `cadlagCompacts`, where `L(·)` is
the lamination coded by the relation `≃`. -/
theorem theorem_3_1_stable {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hZ : ∀ k, 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => boltzmannDissectionLaw μ (q k) (hZ k)) atTop
      (𝓝 ((levyExcLaw θ).map cadlagCompacts)) := by
  sorry

/-- **Theorem 4.5.** Let `(X^exc, H^exc)` be the normalized `θ`-stable excursion and its
continuous height process. Almost surely the relation `≃` of `X^exc` (`cadlagChordRelation`) and
the relation `≈` of `H^exc` (`heightChordRelation`) coincide; in particular `L(X^exc)`, the
lamination coded by `≃`, equals the lamination coded by `≈`, which is `L(H^exc)`. -/
theorem theorem_4_5 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      cadlagChordRelation p.1 = heightChordRelation p.2 ∧
        cadlagCompacts p.1 = codedCompactsOfRelation (heightChordRelation p.2) := by
  sorry

/-- **Theorem 5.1**, endpoints (`1 < θ ≤ 2`): almost surely, for the normalized excursion `X^exc`,
the set `A` of endpoints of chords coded by `≃` (`codedEndpoints`) has Hausdorff dimension
`1 - 1/θ` in `ℂ`. At `θ = 2` the lamination coded by the first-return relation of the continuous
excursion is almost surely the Brownian triangulation `L(e)` of Proposition 2.5 (a separately
proved identification, as in Remark 5.2). -/
theorem theorem_5_1_endpoints {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (codedEndpoints (cadlagChordRelation Z)) = ENNReal.ofReal (1 - 1 / θ) := by
  sorry

/-- **Theorem 5.1**, lamination (`1 < θ ≤ 2`): almost surely, the lamination `L(X^exc)` coded by
`≃`, seen as a subset of `ℂ`, has Hausdorff dimension `2 - 1/θ`. At `θ = 2` the lamination coded
by the first-return relation of the continuous excursion is almost surely the Brownian
triangulation `L(e)` of Proposition 2.5 (a separately proved identification, as in Remark 5.2). -/
theorem theorem_5_1_lamination {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (toPlane (cadlagCompacts Z)) = ENNReal.ofReal (2 - 1 / θ) := by
  sorry

/-- **Theorem 5.1**, faces (`1 < θ < 2`): almost surely, every face `V` of `L(X^exc)` (a connected
component of the closed disk minus the lamination) satisfies `dim (V̄ ∩ 𝕊¹) = 1/θ`, where `V̄` is
the closure of `V` in `ℂ`, `𝕊¹` the unit circle, and `dim` the Hausdorff dimension in `ℂ`. -/
theorem theorem_5_1_faces {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ V ∈ faces (toPlane (cadlagCompacts Z)),
      dimH (@closure ℂ complexTopCStar V ∩ sphereCStar) = ENNReal.ofReal (1 / θ) := by
  sorry


end
end StableLaminations

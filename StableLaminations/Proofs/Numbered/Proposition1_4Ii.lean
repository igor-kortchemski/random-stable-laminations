module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition1_8
public import StableLaminations.Proofs.Numbered.Lemma1_9
public import BGW.LocallyFinite.CriticalSupport

/-!
# Proof of `StableLaminations.proposition_1_4_ii`

The admissible inverse drawing induces an equivalence with fixed-leaf no-unary trees and transports
face weights to their offspring weights.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal BGW.LocallyFinite

namespace StableLaminations.Proofs.Numbered.Proposition1_4Ii

open StableLaminations
open StableLaminations.Proofs.Numbered.Proposition1_8
open StableLaminations.Proofs.Numbered.Lemma1_9

/-- **Proposition 1.4**, second part. -/
theorem main {μ : PMF ℕ} (hc : IsCritical μ) (hμ1 : μ 1 = 0) {n : ℕ}
    (hn : 2 ≤ n) (h : 0 < dissectionNormalizer μ n)
    (φ : PolygonDissection n → PlaneTree)
    (hφ : ∀ Dn, (φ Dn).degreeCount 1 = 0 ∧ (φ Dn).degreeCount 0 = n ∧
      lukasiewiczDissection (φ Dn) = toPlane (polygonDissectionCompact Dn)) :
    ((dissectionPMF μ n h).map fun Dn => (φ Dn).toLocallyFinite).toMeasure =
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw μ.toMeasure)
        (LocallyFinite.leafCountEvent n) := by
  classical
  let F : PolygonDissection n → LocallyFinite.LeafOnlyTree n := fun D =>
    ⟨φ D, (hφ D).2.1, (hφ D).1⟩
  have hF : Function.Bijective F := by
    constructor
    · intro D E hDE
      apply polygonDissectionCompact_injective hn
      apply toPlane_injective
      have htree : φ D = φ E := congrArg Subtype.val hDE
      exact (hφ D).2.2.symm.trans ((congrArg lukasiewiczDissection htree).trans (hφ E).2.2)
    · intro t
      have ht : 0 ∉ t.1.increments := (noUnary_increments_iff t.1).mpr t.2.2
      obtain ⟨D, hD, hdeg⟩ := treeDissection_exists_polygonDissection hn ht t.2.1
      have htne := ne_leaf_of_degreeCount_zero hn t.2.1
      have hdraw : lukasiewiczDissection t.1 = toPlane (polygonDissectionCompact D) := by
        rw [lukasiewiczDissection_eq_toPlane t.1 htne ht, ← hD]
      have hunique := (Lemma1_9.main hn D).1
      have hφD : φ D = t.1 := hunique.unique (hφ D) ⟨t.2.2, t.2.1, hdraw⟩
      exact ⟨D, Subtype.ext hφD⟩
  let e : PolygonDissection n ≃ LocallyFinite.LeafOnlyTree n := Equiv.ofBijective F hF
  have hμ0 : μ 0 ≠ 0 := hc.apply_zero_ne_zero (hμ1 ▸ zero_ne_one)
  have hT : 0 < LocallyFinite.leafOnlyNormalizer μ n :=
    (BGW.Combinatorics.Dissection.leafOnlyNormalizer_pos_iff_dissection μ hμ0 hn).mpr h
  have hweight : ∀ D : PolygonDissection n,
      LocallyFinite.leafOnlyWeight μ (e D) = μ 0 ^ n * dissectionWeight μ D := by
    intro D
    change (((φ D).degrees : Multiset ℕ).map μ).prod = _
    have hdeg := congrArg (fun m : Multiset ℕ => (m.map μ).prod)
      ((Lemma1_9.main hn D).2 (φ D) (hφ D).1 (hφ D).2.1 (hφ D).2.2)
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_replicate,
      Multiset.prod_replicate] at hdeg
    rw [hdeg, dissectionWeight, Finset.prod_eq_multiset_prod, Function.comp_def, mul_comm]
  have hmap : (dissectionPMF μ n h).map e = LocallyFinite.leafOnlyPMF μ n hT := by
    exact (BGW.Probability.map_weightedFinitePMF_of_smul e
      (dissectionWeight μ) (LocallyFinite.leafOnlyWeight μ) (μ 0 ^ n)
      (pow_ne_zero n hμ0) (ENNReal.pow_ne_top (μ.apply_ne_top 0)) hweight
      h.ne' (dissectionNormalizer_ne_top μ n)
      (by rw [← LocallyFinite.leafOnlyNormalizer_eq_sum]; exact hT.ne')
      (by
        rw [← LocallyFinite.leafOnlyNormalizer_eq_sum]
        exact LocallyFinite.leafOnlyNormalizer_ne_top μ n)).2
  rw [← LocallyFinite.map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent μ hμ1 n hT]
  have hg : (dissectionPMF μ n h).map
        ((fun t : LocallyFinite.LeafOnlyTree n => t.1.toLocallyFinite) ∘ e) =
      (LocallyFinite.leafOnlyPMF μ n hT).map (fun t => t.1.toLocallyFinite) := by
    rw [← PMF.map_comp, hmap]
  exact congrArg PMF.toMeasure hg

end StableLaminations.Proofs.Numbered.Proposition1_4Ii

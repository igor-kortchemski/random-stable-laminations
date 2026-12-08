module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition1_8

/-!
# Proof of `StableLaminations.lemma_1_9`

Existence and uniqueness follow from the library's no-unary tree coding of polygon dissections.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Lemma1_9

open StableLaminations
open StableLaminations.Proofs.Numbered.Proposition1_8

theorem noUnary_increments_iff (t : PlaneTree) :
    0 ∉ t.increments ↔ t.degreeCount 1 = 0 := by
  rw [PlaneTree.degreeCount, List.count_eq_zero]
  constructor
  · intro h hmem
    apply h
    exact List.mem_map.mpr ⟨1, hmem, by norm_num⟩
  · intro h hmem
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
    apply h
    have : d = 1 := by omega
    simpa [this] using hd

theorem ne_leaf_of_degreeCount_zero {t : PlaneTree} {n : ℕ} (hn : 2 ≤ n)
    (hleaf : t.degreeCount 0 = n) : t ≠ PlaneTree.leaf := by
  intro ht
  subst t
  change ([0] : List ℕ).count 0 = n at hleaf
  simp at hleaf
  omega

theorem toPlane_injective : Function.Injective
    (toPlane : NonemptyCompacts ClosedDisk → Set ℂ) := by
  intro K L h
  apply SetLike.coe_injective
  exact Subtype.val_injective.image_injective h

/-- **Lemma 1.9.** -/
theorem main {n : ℕ} (hn : 2 ≤ n) (Dn : PolygonDissection n) :
    (∃! t : PlaneTree, t.degreeCount 1 = 0 ∧ t.degreeCount 0 = n ∧
        lukasiewiczDissection t = toPlane (polygonDissectionCompact Dn)) ∧
      ∀ t : PlaneTree, t.degreeCount 1 = 0 → t.degreeCount 0 = n →
        lukasiewiczDissection t = toPlane (polygonDissectionCompact Dn) →
          (t.degrees : Multiset ℕ) =
            (BGW.Combinatorics.Dissection.faces Dn).1.map (fun F => faceDegree F - 1) +
              Multiset.replicate n 0 := by
  obtain ⟨t, ht, hleaf, hcode, hdeg⟩ := polygonDissection_exists_treeDissection hn Dn
  have htne := ne_leaf_of_degreeCount_zero hn hleaf
  have hdraw : lukasiewiczDissection t = toPlane (polygonDissectionCompact Dn) :=
    (lukasiewiczDissection_eq_toPlane t htne ht).trans (congrArg toPlane hcode)
  have hunary : t.degreeCount 1 = 0 := (noUnary_increments_iff t).mp ht
  have hunique : ∀ s : PlaneTree, s.degreeCount 1 = 0 → s.degreeCount 0 = n →
      lukasiewiczDissection s = toPlane (polygonDissectionCompact Dn) → s = t := by
    intro s hs hsleaf hdraws
    have hs0 := (noUnary_increments_iff s).mpr hs
    have hsne := ne_leaf_of_degreeCount_zero hn hsleaf
    apply treeDissection_injective_on_noUnary_leaf_fibre hn ⟨hs0, hsleaf⟩ ⟨ht, hleaf⟩
    apply toPlane_injective
    calc
      toPlane (treeDissection s) = lukasiewiczDissection s :=
        (lukasiewiczDissection_eq_toPlane s hsne hs0).symm
      _ = toPlane (polygonDissectionCompact Dn) := hdraws
      _ = toPlane (treeDissection t) := congrArg toPlane hcode.symm
  refine ⟨⟨t, ⟨hunary, hleaf, hdraw⟩, fun s hs => hunique s hs.1 hs.2.1 hs.2.2⟩, ?_⟩
  intro s hs hsleaf hdraws
  rw [hunique s hs hsleaf hdraws]
  exact hdeg

end StableLaminations.Proofs.Numbered.Lemma1_9

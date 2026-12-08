module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition1_7I

/-!
# Proof of `StableLaminations.proposition_1_7_ii`

Consecutive child starts delimit the fringe of one child.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition1_7Ii

open StableLaminations
open StableLaminations.Proofs.Numbered.Proposition1_7I

private theorem height_eq_length {t : PlaneTree} {n : ℕ} (hn : n < t.size) {u : List ℕ}
    (hu : t.vertices[n]? = some u) : t.height ⟨n, hn⟩ = u.length := by
  have hget : t.vertices[n]'(by simpa using hn) = u := Option.some.inj
    ((List.getElem?_eq_getElem (by simpa using hn)).symm.trans hu)
  simp only [PlaneTree.height, hget]

/-- **Proposition 1.7 (ii).** -/
theorem main (t : PlaneTree) {n : ℕ} (hn : n < t.size) {u : List ℕ}
    (hu : t.vertices[n]? = some u) (_hk : 0 < t.toLocallyFinite.val (paperLabel u)) :
    let k := t.toLocallyFinite.val (paperLabel u)
    let s : ℕ → ℕ := fun i =>
      sInf {l : ℕ | n + 1 ≤ l ∧ t.lukasiewicz l = t.lukasiewicz (n + 1) - ((i : ℤ) - 1)}
    (∀ i, 1 ≤ i → i ≤ k → ∃ hs : s i < t.size, t.height ⟨s i, hs⟩ = t.height ⟨n, hn⟩ + 1) ∧
      ∀ i, 1 ≤ i → i + 1 ≤ k → ∀ j (hj : j < t.size), s i < j → j < s (i + 1) →
        ∀ hs : s i < t.size, t.height ⟨s i, hs⟩ < t.height ⟨j, hj⟩ := by
  dsimp only
  have humem : u ∈ t.vertices := List.mem_of_getElem? hu
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp humem
  have hroot := rootDegree_eq_offspring hs
  constructor
  · intro i hi hik
    have hik' : i ≤ s.rootDegree := by rw [hroot]; exact hik
    have hsi := sInf_eq_faceIndex hn hu hs hi hik'
    have hchild := getElem?_vertices_faceIndex humem hs hi hik'
    have hlt : faceIndex t u i < t.size := by
      exact (List.getElem?_eq_some_iff.mp hchild).1.trans_eq (PlaneTree.length_vertices t)
    rw [hsi]
    refine ⟨hlt, ?_⟩
    rw [height_eq_length _ hchild, height_eq_length hn hu]
    simp
  · intro i hi hik j hj hsij hjsi hsi
    have hik' : i + 1 ≤ s.rootDegree := by rw [hroot]; exact hik
    have hi_le : i ≤ s.rootDegree := by omega
    have hsi_eq := sInf_eq_faceIndex hn hu hs hi hi_le
    have hsi_next_eq := sInf_eq_faceIndex hn hu hs (by omega) hik'
    have hchild := getElem?_vertices_faceIndex humem hs hi hi_le
    have hqlt : i - 1 < s.children.length := by
      have : i + 1 ≤ s.children.length := by simpa only [PlaneTree.rootDegree] using hik'
      omega
    let c := s.children[i - 1]'hqlt
    have hc : s.children[i - 1]? = some c := List.getElem?_eq_getElem hqlt
    have hfringe : t.fringe? (u ++ [i - 1]) = some c := getElem?_fringe_child hs hc
    have hnext := faceIndex_succ_eq hs hc hi hi_le
    let v := t.vertices[j]'(by simpa using hj)
    have hv : t.vertices[j]? = some v := List.getElem?_eq_getElem (by simpa using hj)
    have hprefix : u ++ [i - 1] <+: v :=
      (PlaneTree.isPrefix_iff_dfs_in_fringe hchild hv hfringe).mpr ⟨by omega, by
        rw [← hnext]
        omega⟩
    have hchild' : t.vertices[sInf {l : ℕ | n + 1 ≤ l ∧
        t.lukasiewicz l = t.lukasiewicz (n + 1) - ((i : ℤ) - 1)}]? = some (u ++ [i - 1]) := by
      rw [hsi_eq]
      exact hchild
    rw [height_eq_length _ hchild', height_eq_length hj hv]
    apply lt_of_le_of_ne hprefix.length_le
    intro heq
    have haddr : v = u ++ [i - 1] := (hprefix.eq_of_length heq).symm
    have hji : j = faceIndex t u i := (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
      (by simpa using hj) (hv.trans (haddr ▸ hchild.symm))
    omega

end StableLaminations.Proofs.Numbered.Proposition1_7Ii

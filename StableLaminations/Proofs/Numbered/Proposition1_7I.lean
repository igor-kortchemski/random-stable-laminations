module

public import StableLaminations.DefsAux
public import BGW.Laminations.TreeDissection
public import BGW.Tree.AttachedForestHeight

/-!
# Proof of `StableLaminations.proposition_1_7_i`

The defining infimum is the depth-first starting time of the corresponding child.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition1_7I

open StableLaminations

/-- The DFS index at position `j` around the face dual to `u`.
Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
def faceIndex (t : PlaneTree) (u : List ℕ) (j : ℕ) : ℕ :=
  let s := (t.fringe? u).getD PlaneTree.leaf
  let k := s.children.length
  if j = 0 then t.vertices.idxOf u
  else if j ≤ k then
    t.vertices.idxOf u + 1 + ((s.children.take (j - 1)).map PlaneTree.size).sum
  else if j = k + 1 then t.vertices.idxOf u + s.size
  else t.vertices.idxOf u + 1

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
private theorem getElem?_vertices_child (s : PlaneTree) {q : ℕ} (hq : q < s.rootDegree) :
    s.vertices[1 + ((s.children.take q).map PlaneTree.size).sum]? = some [q] := by
  cases s with
  | node ts =>
    induction ts generalizing q with
    | nil => simp at hq
    | cons c cs ih =>
      cases q with
      | zero =>
        cases c with
        | node rs => simp [PlaneTree.vertices_node]
      | succ q =>
        have hq' : q < cs.length := by simpa using hq
        specialize ih (by simpa only [PlaneTree.rootDegree, PlaneTree.children_node] using hq')
        simp only [PlaneTree.rootDegree, PlaneTree.children_node, List.length_cons,
          Nat.add_lt_add_iff_right] at hq
        simp only [PlaneTree.children_node, List.take_succ_cons, List.map_cons, List.sum_cons,
          PlaneTree.vertices_node, List.mapIdx_cons, List.flatten_cons]
        rw [show c.size + ((cs.take q).map PlaneTree.size).sum =
          (c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum by simp]
        rw [show 1 + ((c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum) =
          (c.vertices.map (fun u => 0 :: u)).length +
            (((cs.take q).map PlaneTree.size).sum + 1) by
              simp only [List.length_map, PlaneTree.length_vertices]
              omega]
        rw [show (c.vertices.map (fun u => 0 :: u)).length +
            (((cs.take q).map PlaneTree.size).sum + 1) =
          ((c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum) + 1 by omega]
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
        have hblocks :
            (cs.mapIdx (fun i t => t.vertices.map (fun u => (i + 1) :: u))) =
            (cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).map
              (List.map (List.modifyHead (· + 1))) := by
          apply List.ext_getElem (by simp)
          intro b hb₁ hb₂
          simp only [List.getElem_mapIdx, List.getElem_map, List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro a ha
          cases a <;> rfl
        have hshift :
            (cs.mapIdx (fun i t => t.vertices.map (fun u => (i + 1) :: u))).flatten =
            ((cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten).map
              (List.modifyHead (· + 1)) := by
          rw [List.map_flatten, ← hblocks]
        simp only [Nat.add_sub_cancel_left]
        rw [hshift, List.getElem?_map]
        have ih' : (cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten[
            ((cs.take q).map PlaneTree.size).sum]? = some [q] := by
          simp only [PlaneTree.children_node] at ih
          rw [show 1 + ((cs.take q).map PlaneTree.size).sum =
            ((cs.take q).map PlaneTree.size).sum + 1 by omega] at ih
          simpa only [PlaneTree.vertices_node, PlaneTree.children_node,
            List.getElem?_cons_succ] using ih
        rw [ih']
        rfl

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
theorem getElem?_fringe_child {t s c : PlaneTree} {u : List ℕ} {q : ℕ}
    (hs : t.fringe? u = some s) (hc : s.children[q]? = some c) :
    t.fringe? (u ++ [q]) = some c := by
  rw [PlaneTree.fringe?_append, hs, Option.bind_some]
  cases s with
  | node ts =>
    simp only [PlaneTree.children_node] at hc
    simp only [PlaneTree.fringe?_node_cons, hc, Option.bind_some, PlaneTree.fringe?_nil]

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
theorem getElem?_vertices_faceIndex {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) (hj : 1 ≤ j)
    (hjk : j ≤ s.rootDegree) :
    t.vertices[faceIndex t u j]? = some (u ++ [j - 1]) := by
  let n := t.vertices.idxOf u
  let q := j - 1
  have hq : q < s.rootDegree := by omega
  have hn : t.vertices[n]? = some u := List.getElem?_idxOf hu
  have hjk' : j ≤ s.children.length := by simpa only [PlaneTree.rootDegree] using hjk
  have hp := PlaneTree.vertices_fringe_prefix hn hs
  have hlocal := getElem?_vertices_child s hq
  have hmap : (s.vertices.map (fun v => u ++ v))[1 +
      ((s.children.take q).map PlaneTree.size).sum]? = some (u ++ [q]) := by
    rw [List.getElem?_map, hlocal]
    rfl
  obtain ⟨rest, hrest⟩ := hp
  have hbound : 1 + ((s.children.take q).map PlaneTree.size).sum < s.vertices.length := by
    exact (List.getElem?_eq_some_iff.mp hlocal).1
  have hglobal : (t.vertices.drop n)[1 +
      ((s.children.take q).map PlaneTree.size).sum]? = some (u ++ [q]) := by
    rw [← hrest, List.getElem?_append_left (by simpa using hbound)]
    exact hmap
  rw [List.getElem?_drop] at hglobal
  have hface : faceIndex t u j = n +
      (1 + ((s.children.take q).map PlaneTree.size).sum) := by
    simp only [faceIndex, hs, Option.getD_some, ite_eq_right (by omega : j ≠ 0),
      ite_eq_left hjk']
    dsimp only [n, q]
    omega
  change t.vertices[faceIndex t u j]? = some (u ++ [q])
  rw [hface]
  exact hglobal

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
theorem faceIndex_succ_eq {t s c : PlaneTree} {u : List ℕ} {j : ℕ}
    (hs : t.fringe? u = some s) (hc : s.children[j - 1]? = some c) (hj : 1 ≤ j)
    (hjk : j ≤ s.rootDegree) :
    faceIndex t u (j + 1) = faceIndex t u j + c.size := by
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp hc
  have hjk' : j ≤ s.children.length := by simpa only [PlaneTree.rootDegree] using hjk
  simp only [faceIndex, hs, Option.getD_some, ite_eq_right (by omega : j ≠ 0),
    ite_eq_right (by omega : j + 1 ≠ 0), ite_eq_left hjk']
  by_cases hlast : j = s.children.length
  · subst j
    simp only [↓reduceIte, Nat.add_sub_cancel]
    cases s with
    | node ts =>
      simp only [PlaneTree.size_node, PlaneTree.children_node] at *
      simp only [Nat.not_succ_le_self, ↓reduceIte]
      have htake : ts.take ts.length = ts.take (ts.length - 1) ++ [c] := by
        calc
          ts.take ts.length = ts.take ((ts.length - 1) + 1) := by congr 1; omega
          _ = ts.take (ts.length - 1) ++ [ts[ts.length - 1]] :=
            List.take_succ_eq_append_getElem (by omega : ts.length - 1 < ts.length)
          _ = ts.take (ts.length - 1) ++ [c] := by rw [hget]
      have hsum : (ts.map PlaneTree.size).sum =
          ((ts.take (ts.length - 1)).map PlaneTree.size).sum + c.size := by
        calc
          (ts.map PlaneTree.size).sum = ((ts.take ts.length).map PlaneTree.size).sum := by
            rw [List.take_length]
          _ = ((ts.take (ts.length - 1) ++ [c]).map PlaneTree.size).sum := by rw [htake]
          _ = _ := by simp
      rw [hsum]
      omega
  · have hle : j + 1 ≤ s.children.length := by omega
    simp only [ite_eq_left hle, Nat.add_sub_cancel]
    have hjtake : s.children.take j = s.children.take (j - 1) ++ [c] := by
      rw [show j = (j - 1) + 1 by omega, List.take_succ_eq_append_getElem hq,
        Nat.add_sub_cancel, hget]
    rw [hjtake]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    omega

/-- The offspring field at the one-based label is the root degree of the fringe. -/
theorem rootDegree_eq_offspring {t s : PlaneTree} {u : List ℕ}
    (hs : t.fringe? u = some s) :
    s.rootDegree = t.toLocallyFinite.val (paperLabel u) := by
  have h := (t.offspringAt_positiveAddress u).symm
  change ((t.fringe? u).map PlaneTree.rootDegree).getD 0 =
    t.toLocallyFinite.val (paperLabel u) at h
  simpa [hs] using h

/-- At each child start the path has dropped the expected number of levels, and it is strictly
above that level at all earlier times after the parent. -/
theorem faceIndex_path_spec {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ s.rootDegree) :
    n + 1 ≤ faceIndex t u j ∧
      t.lukasiewicz (faceIndex t u j) = t.lukasiewicz (n + 1) - ((j : ℤ) - 1) ∧
      ∀ l, n + 1 ≤ l → l < faceIndex t u j →
        t.lukasiewicz (n + 1) - ((j : ℤ) - 1) < t.lukasiewicz l := by
  have humem : u ∈ t.vertices := List.mem_of_getElem? hu
  have hidx : t.vertices.idxOf u = n := by
    have hget := (List.getElem?_eq_some_iff.mp hu).2
    rw [← hget]
    exact (PlaneTree.nodup_vertices t).idxOf_getElem n (by simpa using hn)
  induction j, hj using Nat.le_induction with
  | base =>
      have hchildren : 1 ≤ s.children.length := by
        simpa only [PlaneTree.rootDegree] using hjk
      have hfi : faceIndex t u 1 = n + 1 := by
        simp [faceIndex, hs, hidx, hchildren]
      rw [hfi]
      exact ⟨le_rfl, by ring, fun l hl hlt => by omega⟩
  | succ j hj ih =>
      have hjk' : j ≤ s.rootDegree := by omega
      have hspec := ih hjk'
      have hqlt : j - 1 < s.children.length := by
        have hlen : j ≤ s.children.length := by simpa only [PlaneTree.rootDegree] using hjk'
        omega
      let c := s.children[j - 1]'hqlt
      have hc : s.children[j - 1]? = some c := List.getElem?_eq_getElem hqlt
      have hnext := faceIndex_succ_eq hs hc (by omega) hjk'
      have hchild : t.vertices[faceIndex t u j]? = some (u ++ [j - 1]) :=
        getElem?_vertices_faceIndex humem hs (by omega) hjk'
      have hfringe : t.fringe? (u ++ [j - 1]) = some c := getElem?_fringe_child hs hc
      have hend := PlaneTree.lukasiewicz_fringe_end hchild hfringe
      rw [← hnext] at hend
      refine ⟨by omega, ?_, ?_⟩
      · rw [hend, hspec.2.1]
        push_cast
        ring
      · intro l hl hlt
        by_cases hlold : l < faceIndex t u j
        · have h := hspec.2.2 l hl hlold
          push_cast
          omega
        · have hge : faceIndex t u j ≤ l := by omega
          have hbefore : l < faceIndex t u j + c.size := by omega
          have hg := PlaneTree.lukasiewicz_ge_at_fringe hchild hfringe hge hbefore
          rw [hspec.2.1] at hg
          push_cast
          omega

/-- The defining natural infimum is the child start. -/
theorem sInf_eq_faceIndex {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ s.rootDegree) :
    sInf {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - ((j : ℤ) - 1)} = faceIndex t u j := by
  have hspec := faceIndex_path_spec hn hu hs hj hjk
  have hmem : faceIndex t u j ∈ {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - ((j : ℤ) - 1)} := ⟨hspec.1, hspec.2.1⟩
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! hlt
  have hinf := Nat.sInf_mem (show {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - ((j : ℤ) - 1)}.Nonempty from ⟨faceIndex t u j, hmem⟩)
  exact (ne_of_gt (hspec.2.2 _ hinf.1 hlt)) hinf.2


/-- One path step is the corresponding DFS increment. -/
theorem lukasiewicz_sub_eq_increment (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    t.lukasiewicz (i + 1) - t.lukasiewicz i = t.increments[i]'(by simpa using hi) := by
  have hlen : i < t.increments.length := by simpa using hi
  rw [PlaneTree.lukasiewicz, List.sum_take_succ _ _ hlen]
  simp only [PlaneTree.lukasiewicz]
  ring

/-- The offspring field gives the size of a path step. -/
theorem lukasiewicz_step (t : PlaneTree) {n : ℕ} {u : List ℕ} (hn : n < t.size)
    (hu : t.vertices[n]? = some u) :
    t.lukasiewicz (n + 1) - t.lukasiewicz n =
      (t.toLocallyFinite.val (paperLabel u) : ℤ) - 1 := by
  have hninc : n < t.increments.length := by simpa using hn
  have hstep := congrArg (fun ds : List ℕ => ds[n]?) (PlaneTree.map_degreeAt_vertices t)
  simp only [List.getElem?_map, hu, Option.map_some] at hstep
  have hdegree : t.degrees[n]? = some (PlaneTree.degreeAt t u) := hstep.symm
  have hideg : n < t.degrees.length := by simpa using hn
  have hget : t.degrees[n]'hideg = PlaneTree.degreeAt t u := Option.some.inj
    ((List.getElem?_eq_getElem hideg).symm.trans hdegree)
  have hinc : t.increments[n]'hninc = (PlaneTree.degreeAt t u : ℤ) - 1 := by
    simp only [PlaneTree.increments, List.getElem_map, hget]
  rw [lukasiewicz_sub_eq_increment t hn, hinc]
  have hoff : t.toLocallyFinite.val (PlaneTree.positiveAddress u) = PlaneTree.degreeAt t u :=
    t.offspringAt_positiveAddress u
  change (PlaneTree.degreeAt t u : ℤ) - 1 =
    (t.toLocallyFinite.val (PlaneTree.positiveAddress u) : ℤ) - 1
  rw [hoff]

/-- Leaf counts along the Łukasiewicz path are the library's prefix leaf counts. -/
theorem pathLeafCount_lukasiewicz (t : PlaneTree) {i : ℕ} (hi : i ≤ t.size) :
    pathLeafCount t.lukasiewicz i = excursionLeafCount t.increments i := by
  induction i with
  | zero => simp [pathLeafCount, excursionLeafCount]
  | succ i ih =>
      have hil : i < t.size := by omega
      have hprev := ih (by omega)
      have hlen : i < t.increments.length := by simpa using hil
      have hstep := lukasiewicz_sub_eq_increment t hil
      rw [pathLeafCount, Finset.range_add_one, Finset.filter_insert]
      rw [excursionLeafCount, List.take_succ_eq_append_getElem hlen, List.count_append]
      rw [pathLeafCount] at hprev
      change _ = (t.increments.take i).count (-1) at hprev
      simp only [List.count_singleton]
      rw [← hstep]
      by_cases hleaf : t.lukasiewicz (i + 1) - t.lukasiewicz i = -1
      · simp [hleaf, hprev]
      · simp [hleaf, hprev]

/-- The geometric vertex of the paper agrees with the library's boundary time. -/
theorem pathVertex_lukasiewicz (t : PlaneTree) {i : ℕ} (hi : i ≤ t.size) :
    pathVertex t.lukasiewicz t.size i =
      (boundaryPoint (excursionLeafTime t.increments i) : ℂ) := by
  have hpre := pathLeafCount_lukasiewicz t hi
  have htotal : pathLeafCount t.lukasiewicz t.size = t.increments.count (-1) := by
    rw [pathLeafCount_lukasiewicz t (le_refl _), excursionLeafCount,
      List.take_of_length_le (by simp)]
  simp only [pathVertex, boundaryPoint, excursionLeafTime, hpre, htotal]

/-- The first hit at the level one below the parent is the end of its fringe. -/
theorem sInf_eq_faceIndex_fringe_end {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s) :
    sInf {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - (s.rootDegree : ℤ)} =
        faceIndex t u (s.rootDegree + 1) := by
  have hidx : t.vertices.idxOf u = n := by
    rw [← (List.getElem?_eq_some_iff.mp hu).2]
    exact (PlaneTree.nodup_vertices t).idxOf_getElem n (by simpa using hn)
  have hfi : faceIndex t u (s.rootDegree + 1) = n + s.size := by
    simp [faceIndex, hs, hidx, PlaneTree.rootDegree]
  have hstep := lukasiewicz_step t hn hu
  have hroot := rootDegree_eq_offspring hs
  have hend := PlaneTree.lukasiewicz_fringe_end hu hs
  have hsize : 1 ≤ s.size := PlaneTree.size_pos s
  have hmem : n + s.size ∈ {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - (s.rootDegree : ℤ)} := by
    refine ⟨by omega, ?_⟩
    rw [hend]
    rw [← hroot] at hstep
    omega
  rw [hfi]
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! hlt
  have hinf := Nat.sInf_mem (show {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - (s.rootDegree : ℤ)}.Nonempty from
    ⟨n + s.size, hmem⟩)
  have hinf_low : n + 1 ≤ sInf {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - (s.rootDegree : ℤ)} := hinf.1
  have hinf_path := hinf.2
  have hge := PlaneTree.lukasiewicz_ge_at_fringe hu hs
    (k := sInf {l : ℕ | n + 1 ≤ l ∧
      t.lukasiewicz l = t.lukasiewicz (n + 1) - (s.rootDegree : ℤ)}) (by omega) (by omega)
  rw [← hroot] at hstep
  omega

/-- All face-index conventions agree on the Łukasiewicz path. -/
theorem pathFaceIndex_lukasiewicz (t : PlaneTree) {s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    {j : ℕ} (hk : 0 < s.rootDegree) (hj : 1 ≤ j) (hjk : j ≤ s.rootDegree + 2) :
    pathFaceIndex t.lukasiewicz n j = faceIndex t u j := by
  have hstep := lukasiewicz_step t hn hu
  have hroot := rootDegree_eq_offspring hs
  have hidx : t.vertices.idxOf u = n := by
    rw [← (List.getElem?_eq_some_iff.mp hu).2]
    exact (PlaneTree.nodup_vertices t).idxOf_getElem n (by simpa using hn)
  have hdiff : (t.lukasiewicz (n + 1) - t.lukasiewicz n).toNat + 3 = s.rootDegree + 2 := by
    rw [hstep, ← hroot]
    have hk : 1 ≤ s.rootDegree := hk
    rw [show (s.rootDegree : ℤ) - 1 = ((s.rootDegree - 1 : ℕ) : ℤ) by omega]
    simp
    omega
  by_cases hj1 : j = 1
  · subst j
    have hchildren : 1 ≤ s.children.length := by
      have hk : 1 ≤ s.rootDegree := hk
      simpa only [PlaneTree.rootDegree] using hk
    simp [pathFaceIndex, faceIndex, hs, hchildren, show t.vertices.idxOf u = n by
      rw [← (List.getElem?_eq_some_iff.mp hu).2]
      exact (PlaneTree.nodup_vertices t).idxOf_getElem n (by simpa using hn)]
  · by_cases hjend : j = s.rootDegree + 2
    · subst j
      simp [pathFaceIndex, hdiff, faceIndex, hs, PlaneTree.rootDegree, hidx]
    · have hjle : j ≤ s.rootDegree + 1 := by omega
      have hj2 : 2 ≤ j := by omega
      rw [pathFaceIndex, ite_eq_right (by omega)]
      by_cases hjlast : j = s.rootDegree + 1
      · subst j
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          (sInf_eq_faceIndex_fringe_end hn hu hs)
      · exact sInf_eq_faceIndex hn hu hs (by omega) (by omega)

/-- Face indices up to the closing index are genuine path times. -/
theorem faceIndex_le_size {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ s.rootDegree + 2) :
    faceIndex t u j ≤ t.size := by
  have hidx : t.vertices.idxOf u = n := by
    rw [← (List.getElem?_eq_some_iff.mp hu).2]
    exact (PlaneTree.nodup_vertices t).idxOf_getElem n (by simpa using hn)
  by_cases hjchild : j ≤ s.rootDegree
  · have hget := getElem?_vertices_faceIndex (List.mem_of_getElem? hu) hs hj hjchild
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rw [PlaneTree.length_vertices] at hlt
    exact hlt.le
  · by_cases hjend : j = s.rootDegree + 1
    · have hfi : faceIndex t u j = n + s.size := by
        simp [faceIndex, hs, hidx, PlaneTree.rootDegree, hjend]
      rw [hfi]
      exact PlaneTree.fringe_end_le_size hu hs
    · have hlast : j = s.rootDegree + 2 := by omega
      have hfi : faceIndex t u j = n + 1 := by
        simp [faceIndex, hs, hidx, PlaneTree.rootDegree, hlast]
      omega

/-- **Proposition 1.7 (i).** -/
theorem main (t : PlaneTree) {n : ℕ} {u : List ℕ} (hu : t.vertices[n]? = some u)
    (_hk : 0 < t.toLocallyFinite.val (paperLabel u)) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ t.toLocallyFinite.val (paperLabel u)) :
    t.vertices[sInf {l : ℕ | n + 1 ≤ l ∧
        t.lukasiewicz l = t.lukasiewicz (n + 1) - ((i : ℤ) - 1)}]? = some (u ++ [i - 1]) := by
  have hn : n < t.size := (List.getElem?_eq_some_iff.mp hu).1.trans_eq (PlaneTree.length_vertices t)
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
  have hroot := rootDegree_eq_offspring hs
  have hik' : i ≤ s.rootDegree := by rw [hroot]; exact hik
  rw [sInf_eq_faceIndex hn hu hs hi hik']
  exact getElem?_vertices_faceIndex (List.mem_of_getElem? hu) hs hi hik' 

end StableLaminations.Proofs.Numbered.Proposition1_7I

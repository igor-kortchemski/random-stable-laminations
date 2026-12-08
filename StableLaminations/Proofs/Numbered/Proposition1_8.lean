module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition1_7I
public import StableLaminations.Proofs.Numbered.Definition1_1Dissection

/-!
# Proof of `StableLaminations.proposition_1_8`

The path construction is compared with the library's finite tree dissection, after decoding the
path as a unique plane tree.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Fin.NatCast

namespace StableLaminations.Proofs.Numbered.Proposition1_8

open StableLaminations
open StableLaminations.Proofs.Numbered.Proposition1_7I
open BGW.Laminations.BrownianAux

private theorem faceIndex_formula {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (hs : t.fringe? u = some s) (hj : 1 ≤ j) :
    (if j ≤ s.rootDegree then
        t.vertices.idxOf u + 1 + ((s.children.take (j - 1)).map PlaneTree.size).sum
      else if j = s.rootDegree + 1 then t.vertices.idxOf u + s.size
      else t.vertices.idxOf u + 1) = faceIndex t u j := by
  simp [faceIndex, hs, PlaneTree.rootDegree, Nat.ne_of_gt hj]
  rfl

private theorem rootDegree_lt_size (t : PlaneTree) : t.rootDegree < t.size := by
  cases t with
  | node ts =>
      have h : ts.length ≤ (ts.map PlaneTree.size).sum := by
        induction ts with
        | nil => simp
        | cons c cs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hc := PlaneTree.size_pos c
            omega
      simp only [PlaneTree.rootDegree, PlaneTree.children_node, PlaneTree.size_node]
      omega

private theorem fringe_rootDegree_le_size {t s : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) : s.rootDegree ≤ t.size := by
  have h := PlaneTree.fringe_end_le_size (List.getElem?_idxOf hu) hs
  have hd := rootDegree_lt_size s
  omega

private theorem finite_treeChordRelation (t : PlaneTree) : (treeChordRelation t).Finite := by
  let A : Set (List ℕ × ℕ) := {q | q.1 ∈ t.vertices ∧ 1 ≤ q.2 ∧ q.2 ≤ t.size + 1}
  have hA : A.Finite := by
    dsimp only [A]
    exact (List.finite_toSet t.vertices).prod (Set.finite_Icc 1 (t.size + 1))
  let f : List ℕ × ℕ → unitInterval × unitInterval := fun q =>
    (excursionLeafTime t.increments (faceIndex t q.1 q.2),
      excursionLeafTime t.increments (faceIndex t q.1 (q.2 + 1)))
  apply (hA.image f).subset
  intro p hp
  obtain ⟨u, hu, s, hs, hk, j, hj, hjk, rfl⟩ := mem_treeChordRelation.mp hp
  refine ⟨(u, j), ⟨hu, hj, ?_⟩, ?_⟩
  · exact hjk.trans (Nat.succ_le_succ (fringe_rootDegree_le_size hu hs))
  · dsimp only [f]
    simp only [faceIndex_formula hs hj, faceIndex_formula hs (by omega : 1 ≤ j + 1)]

private theorem closure_codedSet_of_finite {R : Set (unitInterval × unitInterval)}
    (hR : R.Finite) : closure (codedSet R) = codedSet R := by
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  exact hR.isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

theorem image_chord (a b : unitInterval) :
    Subtype.val '' chord a b = segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hball : z ∈ ClosedDisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint a).property (boundaryPoint b).property hz
    exact ⟨⟨z, hball⟩, hz, rfl⟩

private theorem toPlane_codedCompacts_of_finite (R : Set (unitInterval × unitInterval))
    (hR : R.Finite) :
    toPlane (codedCompactsOfRelation R) =
      {1} ∪ ⋃ p ∈ R, segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
  change Subtype.val '' closure (codedSet R) = _
  rw [closure_codedSet_of_finite hR, codedSet, Set.image_union, image_chord,
    Set.image_iUnion]
  simp only [boundaryPoint]
  congr 1
  · simp
  · apply Set.iUnion_congr
    intro p
    rw [Set.image_iUnion]
    apply Set.iUnion_congr
    intro hp
    exact image_chord p.1 p.2

private theorem root_mem_vertices (t : PlaneTree) : [] ∈ t.vertices := by
  rw [PlaneTree.mem_vertices_iff]
  exact ⟨t, PlaneTree.fringe?_nil t⟩

private theorem root_getElem (t : PlaneTree) : t.vertices[0]? = some [] := by
  cases t with
  | node ts => simp [PlaneTree.vertices_node]

private theorem path_pos_of_rootDegree {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    (hk : 0 < s.rootDegree) (hunary : 0 ∉ t.increments) :
    1 ≤ t.lukasiewicz (n + 1) - t.lukasiewicz n := by
  have hstep := lukasiewicz_step t hn hu
  have hroot := rootDegree_eq_offspring hs
  have hdiff : t.lukasiewicz (n + 1) - t.lukasiewicz n ≠ 0 := by
    intro hzero
    apply hunary
    rw [lukasiewicz_sub_eq_increment t hn] at hzero
    exact hzero ▸ List.getElem_mem (show n < t.increments.length by simpa using hn)
  rw [← hroot] at hstep
  omega

private theorem rootDegree_pos_of_path_pos {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    (hp : 1 ≤ t.lukasiewicz (n + 1) - t.lukasiewicz n) : 0 < s.rootDegree := by
  have hstep := lukasiewicz_step t hn hu
  have hroot := rootDegree_eq_offspring hs
  rw [← hroot] at hstep
  omega

private theorem leafRange_eq {t s : PlaneTree} {n : ℕ} {u : List ℕ}
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    (hk : 0 < s.rootDegree) :
    (t.lukasiewicz (n + 1) - t.lukasiewicz n).toNat + 2 = s.rootDegree + 1 := by
  have hstep := lukasiewicz_step t hn hu
  have hroot := rootDegree_eq_offspring hs
  rw [hstep, ← hroot]
  rw [show (s.rootDegree : ℤ) - 1 = ((s.rootDegree - 1 : ℕ) : ℤ) by omega]
  simp
  omega

/-- The paper's path drawing agrees with the finite tree dissection on no-unary trees. -/
theorem lukasiewiczDissection_eq_toPlane (t : PlaneTree) (ht : t ≠ PlaneTree.leaf)
    (hunary : 0 ∉ t.increments) :
    lukasiewiczDissection t = toPlane (treeDissection t) := by
  rw [treeDissection_of_ne ht, toPlane_codedCompacts_of_finite _ (finite_treeChordRelation t)]
  apply Set.Subset.antisymm
  · intro z hz
    simp only [lukasiewiczDissection, pathDissection, Set.mem_iUnion] at hz
    obtain ⟨i, ⟨hi, hp⟩, j, hj, hz⟩ := hz
    have hu : t.vertices[i]? = some (t.vertices[i]'(by simpa using hi)) :=
      List.getElem?_eq_getElem (by simpa using hi)
    let u := t.vertices[i]'(by simpa using hi)
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
    have hk := rootDegree_pos_of_path_pos (by simpa using hi) hu hs hp
    have hrange := leafRange_eq (by simpa using hi) hu hs hk
    rw [hrange] at hj
    have hju : j ≤ s.rootDegree + 1 := hj.2
    right
    refine Set.mem_iUnion₂.mpr ⟨(excursionLeafTime t.increments (faceIndex t u j),
      excursionLeafTime t.increments (faceIndex t u (j + 1))), ?_, ?_⟩
    · apply mem_treeChordRelation.mpr
      refine ⟨u, List.mem_of_getElem? hu, s, hs, hk, j, hj.1, ?_, ?_⟩
      · exact hj.2
      · simp only [faceIndex_formula hs hj.1, faceIndex_formula hs (by omega : 1 ≤ j + 1)]
    · rw [← pathVertex_lukasiewicz t (faceIndex_le_size (by simpa using hi) hu hs hj.1
          (by omega)),
        ← pathVertex_lukasiewicz t (faceIndex_le_size (by simpa using hi) hu hs (by omega : 1 ≤ j + 1)
          (by omega)),
        ← pathFaceIndex_lukasiewicz t (by simpa using hi) hu hs hk hj.1 (by omega),
        ← pathFaceIndex_lukasiewicz t (by simpa using hi) hu hs hk (by omega : 1 ≤ j + 1)
          (by omega)]
      exact hz
  · intro z hz
    rcases hz with hz | hz
    · rw [Set.mem_singleton_iff] at hz
      subst z
      have hroot : 0 < t.rootDegree := by
        cases t with
        | node ts =>
            cases ts with
            | nil => exact (ht rfl).elim
            | cons c cs => simp [PlaneTree.rootDegree]
      have hs : t.fringe? [] = some t := PlaneTree.fringe?_nil t
      have hn : 0 < t.size := PlaneTree.size_pos t
      have hu : t.vertices[0]? = some [] := root_getElem t
      have hp := path_pos_of_rootDegree hn hu hs hroot hunary
      have hrange := leafRange_eq hn hu hs hroot
      simp only [lukasiewiczDissection, pathDissection, Set.mem_iUnion]
      refine ⟨0, ⟨hn, hp⟩, t.rootDegree + 1, ?_, ?_⟩
      · rw [hrange]
        exact ⟨by omega, le_rfl⟩
      · have hidxroot : t.vertices.idxOf [] = 0 := by
          cases t; simp [PlaneTree.vertices_node]
        have hk : 1 ≤ t.rootDegree := hroot
        have hchildren : 1 ≤ t.children.length := by
          simpa only [PlaneTree.rootDegree] using hk
        have hlast : faceIndex t [] (t.rootDegree + 2) = 1 := by
          simp [faceIndex, hs, hidxroot, PlaneTree.rootDegree]
        have hidxlast := pathFaceIndex_lukasiewicz t hn hu hs hroot
          (j := t.rootDegree + 2) (by omega) (by omega)
        rw [show t.rootDegree + 1 + 1 = t.rootDegree + 2 by omega, hidxlast, hlast]
        have hpath : 1 ≤ t.lukasiewicz 1 - t.lukasiewicz 0 := hp
        have hnot : t.lukasiewicz (0 + 1) - t.lukasiewicz 0 ≠ -1 := by omega
        have hzero : pathLeafCount t.lukasiewicz 1 = 0 := by
          unfold pathLeafCount
          rw [show Finset.range 1 = {0} by simp]
          rw [Finset.filter_eq_empty_iff.mpr (by
            intro q hq
            simp only [Finset.mem_singleton] at hq
            subst q
            exact hnot)]
          simp
        have hv : pathVertex t.lukasiewicz t.size 1 = 1 := by
          simp [pathVertex, hzero]
        rw [hv]
        exact right_mem_segment ℝ _ _
    · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨u, humem, s, hs, hk, j, hj, hjk, hp⟩ := mem_treeChordRelation.mp hp
      have hn : t.vertices.idxOf u < t.size := by
        have h := List.idxOf_lt_length_of_mem humem
        simpa using h
      have hu : t.vertices[t.vertices.idxOf u]? = some u := List.getElem?_idxOf humem
      have hpstep := path_pos_of_rootDegree hn hu hs hk hunary
      have hrange := leafRange_eq hn hu hs hk
      have hpj : p = (excursionLeafTime t.increments (faceIndex t u j),
          excursionLeafTime t.increments (faceIndex t u (j + 1))) := by
        rw [hp]
        simp only [faceIndex_formula hs hj, faceIndex_formula hs (by omega : 1 ≤ j + 1)]
      rw [hpj] at hz
      change z ∈ segment ℝ (boundaryPoint (excursionLeafTime t.increments (faceIndex t u j)) : ℂ)
        (boundaryPoint (excursionLeafTime t.increments (faceIndex t u (j + 1))) : ℂ) at hz
      simp only [lukasiewiczDissection, pathDissection, Set.mem_iUnion]
      refine ⟨t.vertices.idxOf u, ⟨hn, hpstep⟩, j, ?_, ?_⟩
      · rw [hrange]
        exact ⟨hj, hjk⟩
      · rw [pathFaceIndex_lukasiewicz t hn hu hs hk hj (by omega),
          pathFaceIndex_lukasiewicz t hn hu hs hk (by omega : 1 ≤ j + 1) (by omega),
          pathVertex_lukasiewicz t (faceIndex_le_size hn hu hs hj (by omega)),
          pathVertex_lukasiewicz t (faceIndex_le_size hn hu hs (by omega : 1 ≤ j + 1)
            (by omega))]
        exact hz


/-- The finite increment word of a path. -/
private def pathWord (Z : ℕ → ℤ) (ζ : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin ζ => Z (i.1 + 1) - Z i.1)

private theorem pathWord_length (Z : ℕ → ℤ) (ζ : ℕ) : (pathWord Z ζ).length = ζ := by
  simp [pathWord]

private theorem pathWord_take_sum (Z : ℕ → ℤ) (ζ : ℕ) {i : ℕ} (hi : i ≤ ζ) :
    ((pathWord Z ζ).take i).sum = Z i - Z 0 := by
  induction i with
  | zero => simp [pathWord]
  | succ i ih =>
      have hlen : i < (pathWord Z ζ).length := by simp [pathWord]; omega
      rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton]
      have hget : (pathWord Z ζ)[i]'hlen = Z (i + 1) - Z i := by simp [pathWord]
      rw [hget, ih (by omega)]
      ring

private theorem pathWord_isTreeExcursion (Z : ℕ → ℤ) (ζ : ℕ) (h0 : Z 0 = 0)
    (hend : Z ζ = -1) (hnonneg : ∀ k < ζ, 0 ≤ Z k)
    (hstep : ∀ i < ζ, Z (i + 1) - Z i = -1 ∨ 1 ≤ Z (i + 1) - Z i) :
    IsTreeExcursion (pathWord Z ζ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_ofFn.mp hx
    rcases hstep i.1 i.2 with h | h <;> omega
  · have hc := pathWord_take_sum Z ζ (le_refl ζ)
    rw [h0, hend, sub_zero] at hc
    have hfull : (pathWord Z ζ).take ζ = pathWord Z ζ :=
      List.take_of_length_le (by simp [pathWord_length])
    rwa [hfull] at hc
  · intro i hi
    rw [pathWord_take_sum Z ζ (by simpa [pathWord_length] using hi.le), h0, sub_zero]
    exact hnonneg i (by simpa [pathWord_length] using hi)

private theorem pathWord_noZero (Z : ℕ → ℤ) (ζ : ℕ)
    (hstep : ∀ i < ζ, Z (i + 1) - Z i = -1 ∨ 1 ≤ Z (i + 1) - Z i) :
    0 ∉ pathWord Z ζ := by
  intro h
  let i : Fin ζ := Classical.choose (List.mem_ofFn.mp h)
  have heq : Z (i.1 + 1) - Z i.1 = 0 := by
    exact Classical.choose_spec (List.mem_ofFn.mp h)
  have hp := hstep i.1 i.2
  have hp0 : Z (i.1 + 1) - Z i.1 = -1 ∨ 0 < Z (i.1 + 1) - Z i.1 := by
    exact hp.imp_right (fun h => lt_of_lt_of_le zero_lt_one h)
  exact hp0.elim
    (fun hn => (show (0 : ℤ) ≠ -1 by norm_num) (heq.symm.trans hn))
    (fun hn => (ne_of_gt hn) heq)

private theorem sInf_eq_candidate_of_eq {Z : ℕ → ℤ} {W : ℕ → ℤ} {ζ n c : ℕ} {d : ℤ}
    (hc : c ≤ ζ) (hZ : ∀ k ≤ ζ, Z k = W k) (hnc : n + 1 ≤ c)
    (hcW : W c = W (n + 1) - d)
    (hstrict : ∀ l, n + 1 ≤ l → l < c → W (n + 1) - d < W l) :
    sInf {l : ℕ | n + 1 ≤ l ∧ Z l = W (n + 1) - d} = c := by
  have hmem : c ∈ {l : ℕ | n + 1 ≤ l ∧ Z l = W (n + 1) - d} := by
    exact ⟨hnc, (hZ c hc).trans hcW⟩
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! hlt
  have hinf := Nat.sInf_mem (show {l : ℕ | n + 1 ≤ l ∧ Z l = W (n + 1) - d}.Nonempty from
    ⟨c, hmem⟩)
  have hsmall : sInf {l : ℕ | n + 1 ≤ l ∧ Z l = W (n + 1) - d} ≤ ζ := by omega
  have hZs := hZ _ hsmall
  rcases hinf with ⟨hinf1, hinf2⟩
  rw [hZs] at hinf2
  exact (ne_of_gt (hstrict _ hinf1 hlt)) hinf2

private theorem leafCount_of_decoded {Z : ℕ → ℤ} {t : PlaneTree} {ζ : ℕ}
    (ht : t.size = ζ) (hZ : ∀ k ≤ ζ, Z k = t.lukasiewicz k) :
    pathLeafCount Z ζ = t.increments.count (-1) := by
  calc
    pathLeafCount Z ζ = pathLeafCount t.lukasiewicz t.size := by
      unfold pathLeafCount
      rw [ht]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases hj : j < ζ
      · rw [hZ (j + 1) (by omega), hZ j (by omega)]
      · simp [hj]
    _ = excursionLeafCount t.increments t.size := pathLeafCount_lukasiewicz t (le_refl _)
    _ = t.increments.count (-1) := by
      rw [excursionLeafCount, List.take_of_length_le (by simp)]

private theorem pathFaceIndex_of_decoded {Z : ℕ → ℤ} {t s : PlaneTree} {ζ n : ℕ}
    {u : List ℕ} (ht : t.size = ζ) (hZ : ∀ k ≤ ζ, Z k = t.lukasiewicz k)
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    {j : ℕ} (hk : 0 < s.rootDegree) (hj : 1 ≤ j) (hjk : j ≤ s.rootDegree + 2) :
    pathFaceIndex Z n j = pathFaceIndex t.lukasiewicz n j := by
  have hZn : Z n = t.lukasiewicz n := hZ n (by omega)
  have hZn1 : Z (n + 1) = t.lukasiewicz (n + 1) := hZ (n + 1) (by omega)
  rw [pathFaceIndex, hZn1, hZn, pathFaceIndex_lukasiewicz t hn hu hs hk hj hjk]
  by_cases hfirst : j = 1 ∨ j = (t.lukasiewicz (n + 1) - t.lukasiewicz n).toNat + 3
  · simp only [hfirst, ↓reduceIte]
    calc
      n + 1 = pathFaceIndex t.lukasiewicz n j := by simp [pathFaceIndex, hfirst]
      _ = faceIndex t u j := pathFaceIndex_lukasiewicz t hn hu hs hk hj hjk
  · simp only [hfirst, ↓reduceIte]
    by_cases hlast : j = s.rootDegree + 1
    · subst j
      have hidx : t.vertices.idxOf u = n := by
        rw [← (List.getElem?_eq_some_iff.mp hu).2]
        exact (PlaneTree.nodup_vertices t).idxOf_getElem n (by simpa using hn)
      have hfi : faceIndex t u (s.rootDegree + 1) = n + s.size := by
        simp [faceIndex, hs, hidx, PlaneTree.rootDegree]
      have hstep := lukasiewicz_step t hn hu
      have hroot := rootDegree_eq_offspring hs
      rw [← hroot] at hstep
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      apply sInf_eq_candidate_of_eq (W := t.lukasiewicz) (ζ := ζ)
        (faceIndex_le_size hn hu hs (by omega) (by omega) |>.trans_eq ht) hZ
      · rw [hfi]
        have hs' := PlaneTree.size_pos s
        omega
      · rw [hfi, PlaneTree.lukasiewicz_fringe_end hu hs]
        omega
      · intro l hl hlt
        rw [hfi] at hlt
        have hge := PlaneTree.lukasiewicz_ge_at_fringe hu hs (by omega) hlt
        omega
    · have hdiff : (t.lukasiewicz (n + 1) - t.lukasiewicz n).toNat + 3 =
          s.rootDegree + 2 := by
        have hr := leafRange_eq hn hu hs hk
        omega
      have hjle : j ≤ s.rootDegree := by omega
      have hspec := faceIndex_path_spec hn hu hs hj hjle
      exact sInf_eq_candidate_of_eq (W := t.lukasiewicz) (ζ := ζ)
        (faceIndex_le_size hn hu hs hj (by omega) |>.trans_eq ht) hZ hspec.1 hspec.2.1 hspec.2.2

private theorem pathLeafCount_prefix_of_decoded {Z : ℕ → ℤ} {t : PlaneTree} {ζ i : ℕ}
    (_ht : t.size = ζ) (hZ : ∀ k ≤ ζ, Z k = t.lukasiewicz k) (hi : i ≤ ζ) :
    pathLeafCount Z i = pathLeafCount t.lukasiewicz i := by
  unfold pathLeafCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hj : j < i
  · rw [hZ (j + 1) (by omega), hZ j (by omega)]
  · simp [hj]

private theorem pathVertex_of_decoded {Z : ℕ → ℤ} {t s : PlaneTree} {ζ n : ℕ}
    {u : List ℕ} (ht : t.size = ζ) (hZ : ∀ k ≤ ζ, Z k = t.lukasiewicz k)
    (hn : n < t.size) (hu : t.vertices[n]? = some u) (hs : t.fringe? u = some s)
    {j : ℕ} (hk : 0 < s.rootDegree) (hj : 1 ≤ j) (hjk : j ≤ s.rootDegree + 2) :
    pathVertex Z ζ (pathFaceIndex Z n j) =
      pathVertex t.lukasiewicz ζ (pathFaceIndex t.lukasiewicz n j) := by
  rw [pathFaceIndex_of_decoded ht hZ hn hu hs hk hj hjk,
    pathFaceIndex_lukasiewicz t hn hu hs hk hj hjk]
  unfold pathVertex
  rw [pathLeafCount_prefix_of_decoded ht hZ
      (faceIndex_le_size hn hu hs hj hjk |>.trans_eq ht),
    pathLeafCount_prefix_of_decoded ht hZ (le_refl ζ)]

private theorem pathDissection_of_decoded {Z : ℕ → ℤ} {t : PlaneTree} {ζ : ℕ}
    (ht : t.size = ζ) (hZ : ∀ k ≤ ζ, Z k = t.lukasiewicz k) :
    pathDissection Z ζ = lukasiewiczDissection t := by
  classical
  ext z
  simp only [pathDissection, lukasiewiczDissection, ht, Set.mem_iUnion]
  constructor
  · rintro ⟨i, ⟨hi, hp⟩, j, hj, hz⟩
    have hu : t.vertices[i]? = some (t.vertices[i]'(by simpa only [PlaneTree.length_vertices, ht] using hi)) :=
      List.getElem?_eq_getElem (by simpa [ht] using hi)
    let u := t.vertices[i]'(by simpa only [PlaneTree.length_vertices, ht] using hi)
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
    have hZn : Z i = t.lukasiewicz i := hZ i (by omega)
    have hZn1 : Z (i + 1) = t.lukasiewicz (i + 1) := hZ (i + 1) (by omega)
    have hp' : 1 ≤ t.lukasiewicz (i + 1) - t.lukasiewicz i := by rwa [← hZn1, ← hZn]
    have hk := rootDegree_pos_of_path_pos (by simpa [ht] using hi) hu hs hp'
    have hjl : j ≤ s.rootDegree + 1 := by
      calc
        j ≤ (t.lukasiewicz (i + 1) - t.lukasiewicz i).toNat + 2 := by
          simpa only [← hZn1, ← hZn] using hj.2
        _ = s.rootDegree + 1 := leafRange_eq (by simpa [ht] using hi) hu hs hk
    refine ⟨i, ⟨hi, hp'⟩, j, ?_, ?_⟩
    · simpa only [← hZn1, ← hZn] using hj
    · rw [← pathVertex_of_decoded ht hZ (by simpa [ht] using hi) hu hs hk hj.1 (by omega),
        ← pathVertex_of_decoded ht hZ (by simpa [ht] using hi) hu hs hk (by omega : 1 ≤ j + 1)
          (by omega)]
      exact hz
  · rintro ⟨i, ⟨hi, hp⟩, j, hj, hz⟩
    have hu : t.vertices[i]? = some (t.vertices[i]'(by simpa only [PlaneTree.length_vertices, ht] using hi)) :=
      List.getElem?_eq_getElem (by simpa [ht] using hi)
    let u := t.vertices[i]'(by simpa only [PlaneTree.length_vertices, ht] using hi)
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
    have hZn : Z i = t.lukasiewicz i := hZ i (by omega)
    have hZn1 : Z (i + 1) = t.lukasiewicz (i + 1) := hZ (i + 1) (by omega)
    have hp' : 1 ≤ Z (i + 1) - Z i := by rwa [hZn1, hZn]
    have hk := rootDegree_pos_of_path_pos (by simpa [ht] using hi) hu hs hp
    have hjl : j ≤ s.rootDegree + 1 := hj.2.trans_eq
      (leafRange_eq (by simpa [ht] using hi) hu hs hk)
    refine ⟨i, ⟨hi, hp'⟩, j, ?_, ?_⟩
    · simpa only [hZn1, hZn] using hj
    · rw [← pathVertex_of_decoded ht hZ (by simpa [ht] using hi) hu hs hk hj.1 (by omega),
        ← pathVertex_of_decoded ht hZ (by simpa [ht] using hi) hu hs hk (by omega : 1 ≤ j + 1)
          (by omega)] at hz
      exact hz

private theorem degreeCount_zero_pos (t : PlaneTree) : 0 < t.degreeCount 0 := by
  induction t with
  | node ts ih =>
      cases ts with
      | nil => simp [PlaneTree.degreeCount]
      | cons c cs =>
          have hc := ih c (by simp)
          have hsum : 0 < c.degreeCount 0 + (cs.map (fun s => s.degreeCount 0)).sum := by omega
          simpa [PlaneTree.degreeCount, PlaneTree.degrees_node, List.count_cons,
            List.count_flatten, Function.comp_def] using hsum

/-- Copied from random-trees-lean, BGW/Laminations/TreeDissection.lean (private there). -/
private theorem leafCount_eq_degreeCount (t : PlaneTree) :
    t.increments.count (-1) = t.degreeCount 0 := by
  have h := List.count_map_of_injective t.degrees (fun d : ℕ => (d : ℤ) - 1)
    (by intro x y hxy; dsimp at hxy; omega) 0
  simpa [PlaneTree.degreeCount, PlaneTree.increments] using h

private theorem noUnary_increments_iff (t : PlaneTree) :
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

private theorem two_le_degreeCount_zero {t : PlaneTree} (ht : t ≠ PlaneTree.leaf)
    (h0 : 0 ∉ t.increments) : 2 ≤ t.degreeCount 0 := by
  cases t with
  | node ts =>
      cases ts with
      | nil => exact (ht rfl).elim
      | cons a cs =>
          cases cs with
          | nil =>
              have hu := (noUnary_increments_iff (PlaneTree.node [a])).mp h0
              simp [PlaneTree.degreeCount, PlaneTree.degrees_node] at hu
          | cons b ds =>
              have ha := degreeCount_zero_pos a
              have hb := degreeCount_zero_pos b
              have hab : 2 ≤ a.degreeCount 0 + b.degreeCount 0 := Nat.add_le_add ha hb
              simp [PlaneTree.degreeCount, PlaneTree.degrees_node,
                List.count_flatten, Function.comp_def] at hab ⊢
              omega

/-- **Proposition 1.8.** -/
theorem main (Z : ℕ → ℤ) (ζ : ℕ) (hζ : 2 ≤ ζ) (h0 : Z 0 = 0) (hend : Z ζ = -1)
    (hnonneg : ∀ k < ζ, 0 ≤ Z k) (hstep : ∀ i < ζ, Z (i + 1) - Z i = -1 ∨ 1 ≤ Z (i + 1) - Z i) :
    IsPolygonDissection (pathLeafCount Z ζ + 1) (pathDissection Z ζ) := by
  obtain ⟨t, ht, _⟩ := (PlaneTree.isTreeExcursion_iff_existsUnique (pathWord Z ζ)).mp
    (pathWord_isTreeExcursion Z ζ h0 hend hnonneg hstep)
  have htsize : t.size = ζ := by
    rw [← PlaneTree.length_increments, ht, pathWord_length]
  have hZ : ∀ k ≤ ζ, Z k = t.lukasiewicz k := by
    intro k hk
    change Z k = (t.increments.take k).sum
    rw [ht, pathWord_take_sum Z ζ hk, h0, sub_zero]
  have htne : t ≠ PlaneTree.leaf := by
    intro hleaf
    rw [hleaf] at htsize
    have hone : PlaneTree.leaf.size = 1 := rfl
    omega
  have ht0 : 0 ∉ t.increments := by
    rw [ht]
    exact pathWord_noZero Z ζ hstep
  have hN : 2 ≤ pathLeafCount Z ζ := by
    rw [leafCount_of_decoded htsize hZ, leafCount_eq_degreeCount]
    exact two_le_degreeCount_zero htne ht0
  have hleaf : t.degreeCount 0 = pathLeafCount Z ζ := by
    rw [leafCount_of_decoded htsize hZ, leafCount_eq_degreeCount]
  obtain ⟨D, hD, _⟩ := treeDissection_exists_polygonDissection hN ht0 hleaf
  have heq : pathDissection Z ζ = toPlane (polygonDissectionCompact D) := by
    calc
      pathDissection Z ζ = lukasiewiczDissection t := pathDissection_of_decoded htsize hZ
      _ = toPlane (treeDissection t) := lukasiewiczDissection_eq_toPlane t htne ht0
      _ = toPlane (polygonDissectionCompact D) := congrArg toPlane hD.symm
  have hm := (Definition1_1Dissection.main hN).2
  have hmem : pathDissection Z ζ ∈ Set.range
      (fun Dn : PolygonDissection (pathLeafCount Z ζ) =>
        toPlane (polygonDissectionCompact Dn)) := ⟨D, heq.symm⟩
  rwa [hm] at hmem

end StableLaminations.Proofs.Numbered.Proposition1_8

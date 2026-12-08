module

public import StableLaminations.DefsAux
public import BGW.Tree.AttachedForestHeight

/-!
# Proof of `StableLaminations.definition_1_6`

The depth-first vertex enumeration is lexicographic, and its entries compute height and
Łukasiewicz increments by lookup.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition1_6

open StableLaminations

/-- The depth-first vertex list is lexicographically sorted.
Copied from random-trees-lean, BGW/Tree/AttachedForestHeight.lean (private there). -/
private theorem pairwise_vertices_lex (t : PlaneTree) : t.vertices.Pairwise (· < ·) := by
  induction t with
  | node ts ih =>
    rw [PlaneTree.vertices_node, List.pairwise_cons]
    constructor
    · intro u hu
      obtain ⟨b, hb, hu⟩ := List.mem_flatten.mp hu
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact List.Lex.nil
    · rw [List.pairwise_flatten]
      constructor
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        rw [List.pairwise_map]
        exact (ih _ (List.getElem_mem hi)).imp fun h => List.Lex.cons h
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_mapIdx, List.getElem_mapIdx] at hi hj ⊢
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact List.Lex.rel hij

private theorem lex_paperLabel {u v : List ℕ} (h : List.Lex (· < ·) u v) :
    List.Lex (· < ·) (paperLabel u) (paperLabel v) := by
  induction h with
  | nil => exact List.Lex.nil
  | rel h => exact List.Lex.rel (Nat.add_lt_add_right h 1)
  | cons h ih => exact List.Lex.cons ih

private theorem pairwise_vertices_paperLabel (t : PlaneTree) :
    (t.vertices.map paperLabel).Pairwise (List.Lex (· < ·)) := by
  rw [List.pairwise_map]
  exact (pairwise_vertices_lex t).imp lex_paperLabel

private theorem mem_map_paperLabel_iff (t : PlaneTree) (u : List ℕ) :
    u ∈ t.vertices.map paperLabel ↔ u ∈ ulamTree t := by
  change u ∈ t.vertices.map PlaneTree.positiveAddress ↔
    LocallyFinite.Present t.toLocallyFinite u
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (PlaneTree.present_toLocallyFinite t v).2 ((PlaneTree.mem_vertices_iff t v).1 hv)
  · intro hu
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
    exact List.mem_map_of_mem ((PlaneTree.mem_vertices_iff t v).2
      ((PlaneTree.present_toLocallyFinite t v).1 hu))

private theorem lukasiewicz_step (t : PlaneTree) {i : ℕ} {u : List ℕ}
    (hi : i < t.size) (hu : t.vertices[i]? = some u) :
    t.lukasiewicz (i + 1) = t.lukasiewicz i + (t.toLocallyFinite.val (paperLabel u) : ℤ) - 1 := by
  have hiinc : i < t.increments.length := by simpa using hi
  have hstep := congrArg (fun ds : List ℕ => ds[i]?) (PlaneTree.map_degreeAt_vertices t)
  simp only [List.getElem?_map, hu, Option.map_some] at hstep
  have hdegree : t.degrees[i]? = some (PlaneTree.degreeAt t u) := hstep.symm
  have hideg : i < t.degrees.length := by simpa using hi
  have hget : t.degrees[i]'hideg = PlaneTree.degreeAt t u := Option.some.inj
    ((List.getElem?_eq_getElem hideg).symm.trans hdegree)
  change (t.increments.take (i + 1)).sum =
    (t.increments.take i).sum + (t.toLocallyFinite.val (paperLabel u) : ℤ) - 1
  rw [List.sum_take_succ _ _ hiinc]
  change (t.increments.take i).sum + t.increments[i] =
    (t.increments.take i).sum + (t.toLocallyFinite.val (paperLabel u) : ℤ) - 1
  simp only [PlaneTree.increments, List.getElem_map, hget]
  change _ + ((PlaneTree.degreeAt t u : ℤ) - 1) =
    _ + (t.toLocallyFinite.val (PlaneTree.positiveAddress u) : ℤ) - 1
  have hoff : t.toLocallyFinite.val (PlaneTree.positiveAddress u) = PlaneTree.degreeAt t u :=
    t.offspringAt_positiveAddress u
  rw [hoff]
  ring

/-- **Definition 1.6**, the vertex enumeration and its path coordinates. -/
theorem main (t : PlaneTree) :
    t.vertices.length = t.size ∧
      (∀ u, u ∈ t.vertices.map paperLabel ↔ u ∈ ulamTree t) ∧
      (t.vertices.map paperLabel).Pairwise (List.Lex (· < ·)) ∧
      (∀ i (hi : i < t.size) u, t.vertices[i]? = some u → t.height ⟨i, hi⟩ = u.length) ∧
      t.lukasiewicz 0 = 0 ∧
      ∀ i u, i < t.size → t.vertices[i]? = some u →
        t.lukasiewicz (i + 1) = t.lukasiewicz i + (t.toLocallyFinite.val (paperLabel u) : ℤ) - 1 := by
  refine ⟨PlaneTree.length_vertices t, mem_map_paperLabel_iff t,
    pairwise_vertices_paperLabel t, ?_, ?_, fun i u => lukasiewicz_step t (i := i) (u := u)⟩
  · intro i hi u hu
    change (t.vertices[i]'(by simpa only [PlaneTree.length_vertices] using hi)).length = u.length
    rw [(List.getElem?_eq_some_iff.mp hu).2]
  · simp [PlaneTree.lukasiewicz]

end StableLaminations.Proofs.Numbered.Definition1_6

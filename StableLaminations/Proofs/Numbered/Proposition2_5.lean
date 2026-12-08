module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Definition2_2
public import StableLaminations.Proofs.BrownianCompacts

/-!
# Proof of `StableLaminations.proposition_2_5`

A continuous Brownian representative identifies the frozen relation and compact with the library's
continuous coding.  Chord-adjoining maximality gives containment; interior contact with a
nondegenerate compatible chord then recovers a pair in the relation.  Degenerate chords are
recovered from the diagonal.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_5

open StableLaminations.Proofs.Numbered.Definition2_2

/-- If a compact set is a coded set with the diagonal, its plane image is the raw chord union. -/
public theorem toPlane_eq_chordUnion_of_coe {K : NonemptyCompacts ClosedDisk}
    {R : Set (unitInterval × unitInterval)} (hdiag : ∀ t : unitInterval, (t, t) ∈ R)
    (hK : (K : Set ClosedDisk) = codedSet R) :
    toPlane K = chordUnion R := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hK] at hz
    rcases hz with hz | hz
    · refine Set.mem_iUnion₂.mpr ⟨(0, 0), hdiag 0, hz⟩
    · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩
  · intro hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
    have hxball : x ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset
        (boundaryPoint p.1).property (boundaryPoint p.2).property hx
    let z : ClosedDisk := ⟨x, hxball⟩
    have hz : z ∈ codedSet R := Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩)
    rw [← hK] at hz
    exact ⟨z, hz, rfl⟩

/-- Equality of library chords implies equality of their plane segments. -/
public theorem paperLeaf_eq_of_chord_eq {p q : unitInterval × unitInterval}
    (h : chord p.1 p.2 = chord q.1 q.2) : paperLeaf p = paperLeaf q := by
  rw [← image_chord p, ← image_chord q, h]

/-- A compatible contained chord occurs in a diagonal relation. -/
public theorem exists_related_of_compatible_of_mem {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) {p : unitInterval × unitInterval}
    (hp : ∀ q ∈ R, paperCompatible p q) (hsub : chord p.1 p.2 ⊆ codedSet R) :
    ∃ q ∈ R, paperLeaf p = paperLeaf q := by
  by_cases hdeg : boundaryPoint p.1 = boundaryPoint p.2
  · refine ⟨(p.1, p.1), hdiag p.1, ?_⟩
    change segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) =
      segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.1 : ℂ)
    rw [← hdeg]
  · have hpnc : ∀ q ∈ R, NonCrossingPair p q := fun q hq =>
      (nonCrossingPair_iff_paperCompatible p q).mpr (hp q hq)
    obtain ⟨w, hw⟩ := StableLaminationDimension.exists_mem_openChord p.1 p.2
    have hwR : w ∈ codedSet R := hsub (openSegment_subset_segment ℝ _ _ hw)
    obtain ⟨q, hq, heq⟩ := StableLaminationDimension.compatibleChord_eq_of_mem
      hdiag hdeg hpnc hw hwR
    exact ⟨q, hq, paperLeaf_eq_of_chord_eq heq⟩

/-- **Proposition 2.5**: the Brownian minimum chords form a maximal geodesic lamination. -/
theorem main :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      toPlane (brownianLamination Z) = chordUnion (minimalityChordRelation Z) ∧
        IsGeodesicLamination (brownianLamination Z) ∧
        IsMaximalPaperFamily (minimalityChordRelation Z) := by
  obtain ⟨g, -, -, h⟩ := ConditionedDissection.exists_brownian_path_section
  filter_upwards [h] with Z hZ
  obtain ⟨heq, hreg, hloop, hmin⟩ := hZ
  let f : C(unitInterval, ℝ) := Real.sqrt 2 • g Z
  have hZf : Z = ofContinuous (T := 1) f := heq
  have hrel : minimalityChordRelation Z = continuousChordRelation f := by
    rw [hZf]
    exact Proofs.BrownianCompacts.minimalityChordRelation_ofContinuous f
  have hcomp : brownianLamination Z = continuousCompacts f := by
    rw [brownianLamination, hrel]
    rfl
  have hdiag : ∀ t : unitInterval, (t, t) ∈ minimalityChordRelation Z := by
    rw [hrel]
    exact continuousChordRelation_refl f
  have hnc : NonCrossingFamily (minimalityChordRelation Z) := by
    rw [hrel]
    exact nonCrossingFamily_continuousChordRelation f hreg.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp, hrel]
    exact toPlane_eq_chordUnion_of_coe (continuousChordRelation_refl f)
      (coe_continuousCompacts f)
  · rw [hcomp]
    exact isGeodesicLamination_continuousCompacts f
      (nonCrossingFamily_continuousChordRelation f hreg.1)
  · constructor
    · intro p hp q hq
      exact (nonCrossingPair_iff_paperCompatible p q).mp (hnc p hp q hq)
    · intro p hp
      have hp' : ∀ q ∈ continuousChordRelation f, paperCompatible p q := by
        intro q hq
        apply hp q
        rw [hrel]
        exact hq
      have hpnc : ∀ q ∈ continuousChordRelation f, NonCrossingPair p q := fun q hq =>
        (nonCrossingPair_iff_paperCompatible p q).mpr (hp' q hq)
      have hsub : chord p.1 p.2 ⊆ codedSet (continuousChordRelation f) := by
        rw [← coe_continuousCompacts]
        exact continuousCompacts_maximal f hloop hmin p hpnc
      obtain ⟨q, hq, he⟩ := exists_related_of_compatible_of_mem
        (continuousChordRelation_refl f) hp' hsub
      refine ⟨q, ?_, he⟩
      rw [hrel]
      exact hq

end StableLaminations.Proofs.Numbered.Proposition2_5

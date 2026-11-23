import Feit.Conductor
import Feit.CyclicFieldDegreeContainment

/-! The cyclic-degree criterion for literal rational subfields of the complex
numbers, with all finite-ambient restrictions and scalar towers transported. -/

noncomputable section
namespace Feit.CyclicFieldDegreeContainment

theorem restrict_relfinrank {K F E : IntermediateField ℚ ℂ}
    (hKE : K ≤ E) (hFE : F ≤ E) :
    (IntermediateField.restrict hKE).relfinrank (IntermediateField.restrict hFE) =
      K.relfinrank F := by
  have h := IntermediateField.relfinrank_map_map
    (IntermediateField.restrict hKE) (IntermediateField.restrict hFE) E.val
  change (IntermediateField.lift (IntermediateField.restrict hKE)).relfinrank
    (IntermediateField.lift (IntermediateField.restrict hFE)) = _ at h
  simpa only [IntermediateField.lift_restrict] using h.symm

/-- Relative degree divisibility implies actual complex-field containment
when the relative Galois group of the specified finite ambient is cyclic. -/
theorem relative_le_of_relfinrank_dvd
    {K F L E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (hKE : K ≤ E) (hFE : F ≤ E) (hLE : L ≤ E)
    (hKF : K ≤ F) (hKL : K ≤ L)
    (hcyc : IsCyclic (IntermediateField.restrict hKE).fixingSubgroup)
    (hdegree : K.relfinrank F ∣ K.relfinrank L) : F ≤ L := by
  let K' := IntermediateField.restrict hKE
  let F' := IntermediateField.restrict hFE
  let L' := IntermediateField.restrict hLE
  have hKF' : K' ≤ F' := fun x hx =>
    (IntermediateField.mem_restrict hFE x).mpr
      (hKF ((IntermediateField.mem_restrict hKE x).mp hx))
  have hKL' : K' ≤ L' := fun x hx =>
    (IntermediateField.mem_restrict hLE x).mpr
      (hKL ((IntermediateField.mem_restrict hKE x).mp hx))
  letI : IsCyclic K'.fixingSubgroup := hcyc
  letI : IsCyclic Gal(E/K') :=
    isCyclic_of_surjective (IntermediateField.fixingSubgroupEquiv K').toMonoidHom
      (IntermediateField.fixingSubgroupEquiv K').surjective
  letI : IsGalois K' E := IsGalois.tower_top_of_isGalois ℚ K' E
  have hF := restrict_relfinrank hKE hFE
  have hL := restrict_relfinrank hKE hLE
  rw [IntermediateField.relfinrank_eq_finrank_of_le hKF'] at hF
  rw [IntermediateField.relfinrank_eq_finrank_of_le hKL'] at hL
  have hcontained := intermediate_le_of_finrank_dvd
    (IntermediateField.extendScalars hKF') (IntermediateField.extendScalars hKL')
    (by simpa only [hF, hL] using hdegree)
  intro x hx
  exact (IntermediateField.mem_restrict hLE ⟨x, hFE hx⟩).mp
    (hcontained ((IntermediateField.mem_restrict hFE ⟨x, hFE hx⟩).mpr hx))

end Feit.CyclicFieldDegreeContainment

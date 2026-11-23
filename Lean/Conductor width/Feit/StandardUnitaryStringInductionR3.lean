import Feit.JordanStringUnitaryInductionR3
import Feit.StandardMatrixReindexConjugationR3
import Feit.StandardUnitaryInductionR3

/-! Equal-string row reindexing gives the same actual induced character in
the common standard GU. The two chosen Hermitian isometries are compared by
their explicit ratio and a permutation unit. Its Gram identity is proved,
so actual character conjugacy applies inside GU itself. -/

noncomputable section
namespace Feit.StandardUnitaryStringInductionR3
open CenteredJordanSumR2 CenteredStandardUnitaryGroupR3
open CenteredHermitianStandardIsometryR3 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryCorrectedGroupsR3 HermitianIsometryGroupEquivR3
open JordanStringReindexR3 JordanStringMatrixReindexR3 JordanStringHermitianReindexR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))
    (n : ℕ) (hsize : ∑ s, lengths s = n) (hsize' : ∑ t, lengths' t = n)

def coordinates : Index lengths ≃ Fin n := (standardIndexEquiv lengths).trans (finCongr hsize)

theorem ambient_val (u : UnitaryStaircaseInductionR3.GU F K hquad lengths) :
    (StandardUnitaryInductionR3.ambientEquiv F K hquad lengths n hsize u).val =
      unitReindex (coordinates lengths n hsize)
        ((sourceIsometry F K hquad lengths)⁻¹ * u.val * sourceIsometry F K hquad lengths) := by
  change unitReindex (finCongr hsize) (standardUnitaryEquiv F K hquad lengths u).val = _
  rw [standardUnitaryEquiv_val]
  rfl

def conjugator : (Matrix (Fin n) (Fin n) K)ˣ :=
  StandardMatrixReindexConjugationR3.conjugator K
    (coordinates lengths n hsize) (coordinates lengths' n hsize')
    (indexEquiv lengths lengths' e hlen)
    (sourceIsometry F K hquad lengths) (sourceIsometry F K hquad lengths')

theorem mapped_isometry_gram :
    transposeUnit (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
        (unitReindex (indexEquiv lengths lengths' e hlen) (sourceIsometry F K hquad lengths')) *
      hermitianUnit F K hquad lengths *
        unitReindex (indexEquiv lengths lengths' e hlen) (sourceIsometry F K hquad lengths') = 1 := by
  apply Units.ext
  have h := congrArg (matrixEquiv K lengths lengths' e hlen)
    (sourceIsometry_gram F K hquad lengths')
  simp only [map_mul, map_one] at h
  rw [← transpose_map K lengths lengths' e hlen,
    hermitianForm_eq F K hquad lengths lengths' e hlen] at h
  exact h

theorem conjugator_mem : conjugator F K hquad lengths lengths' e hlen n hsize hsize' ∈
    standardGU F K hquad n := by
  rw [mem_standardGU]
  have hS : transposeUnit (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (sourceIsometry F K hquad lengths) * hermitianUnit F K hquad lengths *
      sourceIsometry F K hquad lengths = 1 := Units.ext (sourceIsometry_gram F K hquad lengths)
  exact congrArg Units.val (StandardMatrixReindexConjugationR3.conjugator_unitary K
    (coordinates lengths n hsize) (coordinates lengths' n hsize')
    (indexEquiv lengths lengths' e hlen) (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
    (hermitianUnit F K hquad lengths) (sourceIsometry F K hquad lengths)
    (sourceIsometry F K hquad lengths') hS (mapped_isometry_gram F K hquad lengths lengths' e hlen))

def conjugatorInGU : standardGU F K hquad n :=
  ⟨conjugator F K hquad lengths lengths' e hlen n hsize hsize',
    conjugator_mem F K hquad lengths lengths' e hlen n hsize hsize'⟩

theorem ambient_identity (u : UnitaryStaircaseInductionR3.GU F K hquad lengths') :
    StandardUnitaryInductionR3.ambientEquiv F K hquad lengths n hsize
        (unitaryEquiv F K hquad lengths lengths' e hlen u) =
      conjugatorInGU F K hquad lengths lengths' e hlen n hsize hsize' *
        StandardUnitaryInductionR3.ambientEquiv F K hquad lengths' n hsize' u *
          (conjugatorInGU F K hquad lengths lengths' e hlen n hsize hsize')⁻¹ := by
  apply Subtype.ext
  change _ = conjugator F K hquad lengths lengths' e hlen n hsize hsize' *
    (StandardUnitaryInductionR3.ambientEquiv F K hquad lengths' n hsize' u).val *
      (conjugator F K hquad lengths lengths' e hlen n hsize hsize')⁻¹
  rw [ambient_val, ambient_val, unitaryEquiv_val]
  exact StandardMatrixReindexConjugationR3.conjugator_identity K
    (coordinates lengths n hsize) (coordinates lengths' n hsize')
    (indexEquiv lengths lengths' e hlen)
    (sourceIsometry F K hquad lengths) (sourceIsometry F K hquad lengths') u.val

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

include e hlen in
theorem induced_eq (g : standardGU F K hquad n) :
    StandardUnitaryInductionR3.induced F K hquad lengths n hsize p g =
      StandardUnitaryInductionR3.induced F K hquad lengths' n hsize' p g := by
  let u := (StandardUnitaryInductionR3.ambientEquiv F K hquad lengths' n hsize').symm g
  let P := conjugatorInGU F K hquad lengths lengths' e hlen n hsize hsize'
  have hc : StandardUnitaryInductionR3.induced F K hquad lengths n hsize p (P * g * P⁻¹) =
      StandardUnitaryInductionR3.induced F K hquad lengths n hsize p g := by
    rw [← StandardUnitaryInductionR3.inducedRepresentation_character]
    exact Representation.char_conj
      (StandardUnitaryInductionR3.inducedRepresentation F K hquad lengths n hsize p) g P
  have h := StandardUnitaryInductionR3.induced_transport F K hquad lengths n hsize p
    (unitaryEquiv F K hquad lengths lengths' e hlen u)
  rw [JordanStringUnitaryInductionR3.induced_transport F K hquad lengths lengths' e hlen p] at h
  rw [← StandardUnitaryInductionR3.induced_transport F K hquad lengths' n hsize' p u] at h
  have hu : StandardUnitaryInductionR3.ambientEquiv F K hquad lengths' n hsize' u = g :=
    (StandardUnitaryInductionR3.ambientEquiv F K hquad lengths' n hsize').apply_symm_apply g
  rw [ambient_identity F K hquad lengths lengths' e hlen n hsize hsize', hu] at h
  exact hc.symm.trans h

end Feit.StandardUnitaryStringInductionR3

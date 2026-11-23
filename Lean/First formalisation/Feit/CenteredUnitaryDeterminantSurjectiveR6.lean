import Feit.CenteredUnitaryAmbientDeterminantR3
import Feit.StandardUnitaryDeterminantQuotientR3

/-! The literal determinant of the full signed source unitary group is
surjective whenever its total dimension is positive. The proved source
Hermitian isometry and coordinate reindexing preserve the actual matrix
determinant; the standard group's diagonal-unit construction therefore
supplies every norm-one scalar. No source string of length one is required.
This is the ambient surjectivity needed by actual determinant-kernel orbit
counts, not a stabilizer-image, orbit-count or eta-multiplicity premise. -/

noncomputable section
open scoped BigOperators
namespace Feit.CenteredUnitaryDeterminantSurjectiveR6
open CenteredUnitaryFiltrationR2 CenteredUnitaryAmbientDeterminantR3
open CenteredStandardUnitaryGroupR3 StandardUnitaryDeterminantQuotientR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem ambientDet_standard (u : unitarySubgroup F K hquad lengths) :
    determinantHom F K hquad (∑ s, lengths s)
        (standardUnitaryEquiv F K hquad lengths u) =
      ambientDet F K hquad lengths u := by
  apply Subtype.ext
  apply Units.ext
  exact standardUnitaryEquiv_det F K hquad lengths u

theorem ambientDet_surjective (hsize : 0 < ∑ s, lengths s) :
    Function.Surjective (ambientDet F K hquad lengths) := by
  intro z
  obtain ⟨u, hu⟩ := determinantHom_surjective F K hquad (∑ s, lengths s) hsize z
  refine ⟨(standardUnitaryEquiv F K hquad lengths).symm u, ?_⟩
  calc
    ambientDet F K hquad lengths ((standardUnitaryEquiv F K hquad lengths).symm u) =
        determinantHom F K hquad (∑ s, lengths s)
          (standardUnitaryEquiv F K hquad lengths
            ((standardUnitaryEquiv F K hquad lengths).symm u)) :=
      (ambientDet_standard F K hquad lengths _).symm
    _ = z := by rw [MulEquiv.apply_symm_apply]; exact hu

end Feit.CenteredUnitaryDeterminantSurjectiveR6

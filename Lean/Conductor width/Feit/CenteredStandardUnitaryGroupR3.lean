import Feit.CenteredHermitianStandardIsometryR3
import Feit.HermitianIsometryGroupEquivR3

/-! The signed source unitary group is explicitly equivalent to the identity
Gram unitary group on Fin(sum lengths). Every change of form is constructed
from the actual coefficients. Thus equal total dimensions lead to one
standard ambient group, with no supplied isometry or classification input. -/

noncomputable section
namespace Feit.CenteredStandardUnitaryGroupR3
open CenteredJordanSumR2 CenteredUnitaryCayleyR2 CenteredStringHermitianR2
open CenteredUnitaryFiltrationR2
open QuadraticFiniteFieldTraceOneR2 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryFixedPointsR3 FiniteUnitaryFixedMatricesR3
open CenteredHermitianStandardIsometryR3 HermitianIsometryGroupEquivR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- Literal standard finite unitary group, with identity Gram matrix. -/
def standardGU (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) K)ˣ :=
  unitaryGroup (sigma F K hquad).toRingEquiv 1

theorem mem_standardGU (n : ℕ) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    u ∈ standardGU F K hquad n ↔ (u.val.map (sigma F K hquad)).transpose * u.val = 1 := by
  rw [standardGU, mem_unitaryGroup, Units.val_one, mul_one]
  rfl

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def standardIndexEquiv : Index lengths ≃ Fin (∑ s, lengths s) :=
  (Fintype.equivFin (Index lengths)).trans (finCongr (by simp [Index, Fintype.card_sigma]))

/-- Explicit conjugation by the constructed source isometry, then a literal
coordinate reindexing into the common standard group. -/
def standardUnitaryEquiv : unitarySubgroup F K hquad lengths ≃*
    standardGU F K hquad (∑ s, lengths s) :=
  ((MulEquiv.subgroupCongr (source_unitary_eq F K hquad lengths)).trans
    (groupEquiv (sigma F K hquad).toRingEquiv (hermitianUnit F K hquad lengths) 1
      (sourceIsometry F K hquad lengths) (sourceIsometry_gram F K hquad lengths)).symm).trans
    (standardReindexEquiv (standardIndexEquiv lengths) (sigma F K hquad).toRingEquiv)

theorem standardUnitaryEquiv_val (u : unitarySubgroup F K hquad lengths) :
    (standardUnitaryEquiv F K hquad lengths u).val =
      unitReindex (standardIndexEquiv lengths)
        ((sourceIsometry F K hquad lengths)⁻¹ * u.val * sourceIsometry F K hquad lengths) := by
  change unitReindex (standardIndexEquiv lengths)
    ((MulAut.conj (sourceIsometry F K hquad lengths)).symm u.val) = _
  rfl

theorem standardUnitaryEquiv_det (u : unitarySubgroup F K hquad lengths) :
    Matrix.det (standardUnitaryEquiv F K hquad lengths u).val.val = Matrix.det u.val.val := by
  rw [standardUnitaryEquiv_val]
  change Matrix.det (Matrix.reindex (standardIndexEquiv lengths) (standardIndexEquiv lengths)
    (((sourceIsometry F K hquad lengths)⁻¹ * u.val * sourceIsometry F K hquad lengths).val)) = _
  rw [Matrix.det_reindex_self]
  change Matrix.det (((sourceIsometry F K hquad lengths)⁻¹).val * u.val.val *
    (sourceIsometry F K hquad lengths).val) = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Units.inv_mul, Matrix.det_one, one_mul]

end Feit.CenteredStandardUnitaryGroupR3

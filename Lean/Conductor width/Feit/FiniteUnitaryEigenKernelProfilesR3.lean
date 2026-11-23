import Feit.MatrixUnitaryEigenKernelFrobeniusR3
import Feit.CenteredUnitaryFixedPointsR3

/-! Actual finite signed unitary matrices have generalized eigen-kernel
profiles constant on the inverse-q orbits in an algebraic extension.
The fixed-point equation follows from the constructed finite unitary group
and its literal coefficient embedding, rather than being an extra premise. -/

noncomputable section
namespace Feit.FiniteUnitaryEigenKernelProfilesR3
open MatrixEigenKernelCoefficientsR3 MatrixUnitaryEigenKernelFrobeniusR3
open CenteredUnitaryFixedPointsR3 CenteredUnitaryFiltrationR2 FiniteFieldFixedMatricesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The literal x ↦ x^(-q) permutation of the ambient scalar units. -/
def inverseFrobenius : Lˣ ≃* Lˣ := scalarTwist (qFrobeniusEquiv F L)

@[simp] theorem inverseFrobenius_val (a : Lˣ) :
    (inverseFrobenius F L a : L) = ((a : L) ^ Nat.card F)⁻¹ := by
  simp only [inverseFrobenius, scalarTwist_val, qFrobeniusEquiv_apply]

theorem profile_inverse_frobenius (u : unitarySubgroup F K hquad lengths)
    (a : Lˣ) (k : ℕ) :
    profile (u.val.val.map e) (((a : L) ^ Nat.card F)⁻¹) k =
      profile (u.val.val.map e) (a : L) k := by
  let v := unitaryFixedEquiv F K L hquad e lengths u
  have hv := (mem_ambientFixed F K L hquad e lengths v.val).mp v.property
  have h := profile_twisted_fixed (qFrobeniusEquiv F L)
    (CenteredSignedDatumFrobeniusR3.extendedHermitianUnit F K hquad lengths e.toRingHom)
    v.val hv a k
  change profile (u.val.val.map e) (scalarTwist (qFrobeniusEquiv F L) a : L) k =
    profile (u.val.val.map e) (a : L) k at h
  simpa only [scalarTwist_val, qFrobeniusEquiv_apply] using h

theorem profile_sameCycle (u : unitarySubgroup F K hquad lengths)
    (a b : Lˣ) (hab : Equiv.Perm.SameCycle (inverseFrobenius F L).toEquiv a b) (k : ℕ) :
    profile (u.val.val.map e) (b : L) k = profile (u.val.val.map e) (a : L) k := by
  let v := unitaryFixedEquiv F K L hquad e lengths u
  have hv := (mem_ambientFixed F K L hquad e lengths v.val).mp v.property
  exact profile_twisted_fixed_sameCycle (qFrobeniusEquiv F L)
    (CenteredSignedDatumFrobeniusR3.extendedHermitianUnit F K hquad lengths e.toRingHom)
    v.val hv a b hab k

end Feit.FiniteUnitaryEigenKernelProfilesR3

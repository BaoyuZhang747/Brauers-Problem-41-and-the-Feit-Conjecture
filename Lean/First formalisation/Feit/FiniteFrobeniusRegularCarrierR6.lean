import Feit.FiniteFrobeniusFixedFieldR6
import Feit.FiniteFieldMatrixCarrier
import Feit.FiniteFieldTorusNormR3
import Feit.DeterminantScalarTorusR5

/-! An actual cycle torus acts by multiplication on its literal fixed
subfield, using the proved Fin r basis. The embedding is injective, and
its determinant is the actual field norm, equivalently the existing
degree-one torus norm under the original coefficient embedding. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteFrobeniusRegularCarrierR6
open FiniteFrobeniusFixedFieldR6 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteTorusNormR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (r : ℕ) (hr : 0<r)

def embedding : fixedTorus (scalarFrobenius F L) r →*
    Matrix.GeneralLinearGroup (Fin r) F :=
  (FiniteFieldMatrixCarrier.regular (basis F L r hr)).comp (unitsEquiv F L r).symm.toMonoidHom

theorem embedding_injective : Function.Injective (embedding F L r hr) :=
  (FiniteFieldMatrixCarrier.regular_injective (basis F L r hr)).comp
    (unitsEquiv F L r).symm.injective

theorem determinant_fieldNorm (x : fixedTorus (scalarFrobenius F L) r) :
    (Matrix.GeneralLinearGroup.det (embedding F L r hr x):F)=
      Algebra.norm F ((unitsEquiv F L r).symm x : field F L r) :=
  FiniteFieldMatrixCarrier.regular_det (basis F L r hr) _

theorem determinant_power (x : fixedTorus (scalarFrobenius F L) r) :
    algebraMap F L (Matrix.GeneralLinearGroup.det (embedding F L r hr x):F)=
      (x.val:L)^(∑i∈Finset.range r,Nat.card F^i) := by
  letI := finite F L r hr
  rw [determinant_fieldNorm]
  have hn := congrArg (field F L r).subtype
    (FiniteField.algebraMap_norm_eq_pow_sum F (field F L r)
      ((unitsEquiv F L r).symm x : field F L r))
  rw [finrank F L r hr] at hn
  change algebraMap F L (Algebra.norm F ((unitsEquiv F L r).symm x : field F L r))=
    (((unitsEquiv F L r).symm x : field F L r):L)^(∑i∈Finset.range r,Nat.card F^i) at hn
  rw [unitsEquiv_symm_val] at hn
  exact hn

theorem determinant_torusNorm (x : fixedTorus (scalarFrobenius F L) r) :
    DeterminantScalarTorusR5.linearUnitsEquiv F L
      (Matrix.GeneralLinearGroup.det (embedding F L r hr x))=
        ScalarTorusNormDivisorsR3.normTo (scalarFrobenius F L) r 1 (one_dvd r) x := by
  apply Subtype.ext
  apply Units.ext
  change algebraMap F L (Matrix.GeneralLinearGroup.det (embedding F L r hr x):F)=
    ((normProduct ((scalarFrobenius F L)^1) (r/1) x.val:Lˣ):L)
  simp only [pow_one,Nat.div_one]
  rw [ScalarTorusNormR3.normProduct_zpow (scalarFrobenius F L) (Nat.card F:ℤ)
    (fun a => by simpa only [zpow_natCast] using
      FiniteFrobeniusPowerTransformR3.linear_apply F L a)]
  simpa only [← Nat.cast_pow,← Nat.cast_sum,zpow_natCast,Units.val_pow_eq_pow_val] using
    determinant_power F L r hr x

end Feit.FiniteFrobeniusRegularCarrierR6

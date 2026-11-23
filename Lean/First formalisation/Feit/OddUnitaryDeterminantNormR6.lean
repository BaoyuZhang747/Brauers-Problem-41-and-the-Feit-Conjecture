import Feit.OddUnitaryTorusActionR6
import Feit.FiniteFrobeniusRegularCarrierR6
import Feit.FiniteOddTorusNormR6

/-! The determinant of the actual odd trace-Hermitian torus action is
exactly the original degree-one unitary torus norm, in the same embedding
into L. This follows from the actual finite-field norm and the proved
odd-orbit permutation identity, without a determinant comparison premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryDeterminantNormR6
open OddUnitaryTorusFieldR6 OddUnitaryTorusActionR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open QuadraticFiniteFieldTraceOneR2 QuadraticSquareTorusPairingR6
open FiniteTorusNormR3 ScalarTorusNormDivisorsR3 QuadraticOutsidePairingR6

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (r : ℕ) (hr : 0<r)

local notation "phi" => inverseFrobenius F L

theorem determinant_squareNorm (x : fixedTorus phi r) :
    embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e r hr x))=
      normProduct (phi^2) r x.val := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  let y := (quadraticEquiv F K L hquad e r).symm
    (DivisorTorusPairingR4.inclusion phi r (2*r) (dvd_mul_left r 2) x)
  have hy : y.val=x.val := by
    have hh := quadraticEquiv_val F K L hquad e r y
    rw [MulEquiv.apply_symm_apply] at hh
    exact hh.symm
  have hn := congrArg Subtype.val
    (FiniteFrobeniusRegularCarrierR6.determinant_torusNorm K L r hr y)
  change embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e r hr x))=
    normProduct ((FiniteMatrixPrimaryOrbitsR3.scalarFrobenius K L)^1) (r/1) y.val at hn
  simp only [pow_one,Nat.div_one,hy] at hn
  change embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e r hr x))=
    normProduct (QuadraticScalarFrobeniusR6.frobenius F K L hquad e) r x.val at hn
  rw [← QuadraticScalarFrobeniusR6.square_eq F K L hquad e] at hn
  exact hn

theorem determinant_original_norm (ho : Odd r) (x : fixedTorus phi r) :
    embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e r hr x))=
      (normTo phi r 1 (one_dvd r) x).val := by
  rw [determinant_squareNorm F K L hquad e r hr,
    FiniteOddTorusNormR6.normProduct_square_fixed phi r ho]
  change normProduct phi r x.val=normProduct (phi^1) (r/1) x.val
  rw [pow_one,Nat.div_one]

end Feit.OddUnitaryDeterminantNormR6

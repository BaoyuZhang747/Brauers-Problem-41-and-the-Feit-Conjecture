import Feit.OddUnitaryTraceHermitianR6
import Feit.QuadraticSquareTorusPairingR6
import Feit.FiniteFieldMatrixCarrier

/-! The original odd inverse-Frobenius torus acts on its SAME-L field by
norm-one multiplication. The original underlying scalar is retained, the
action is faithful and preserves the proved nondegenerate trace-Hermitian
form. The Fin r regular matrices are actual multiplication matrices; no
standard-unitary isometry or geometric torus comparison is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryTorusActionR6
open OddUnitaryTorusFieldR6 OddUnitaryTraceHermitianR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open QuadraticFiniteFieldTraceOneR2 QuadraticSquareTorusPairingR6

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (r : ℕ)

local notation "E" => carrier F K L hquad e r
local notation "phi" => inverseFrobenius F L

def torusUnit : fixedTorus phi r →* Eˣ := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact (FiniteFrobeniusFixedFieldR6.unitsEquiv K L r).symm.toMonoidHom.comp
    ((quadraticEquiv F K L hquad e r).symm.toMonoidHom.comp
      (DivisorTorusPairingR4.inclusion phi r (2*r) (dvd_mul_left r 2)))

theorem torusUnit_val (x : fixedTorus phi r) :
    ((torusUnit F K L hquad e r x:E):L)=(x.val:L) := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  let y := DivisorTorusPairingR4.inclusion phi r (2*r) (dvd_mul_left r 2) x
  change (((FiniteFrobeniusFixedFieldR6.unitsEquiv K L r).symm
    ((quadraticEquiv F K L hquad e r).symm y):FiniteFrobeniusFixedFieldR6.field K L r):L)=(x.val:L)
  rw [FiniteFrobeniusFixedFieldR6.unitsEquiv_symm_val]
  have hy := quadraticEquiv_val F K L hquad e r ((quadraticEquiv F K L hquad e r).symm y)
  rw [MulEquiv.apply_symm_apply] at hy
  exact congrArg (fun u : Lˣ => (u:L)) hy.symm

theorem torusUnit_norm (ho : Odd r) (x : fixedTorus phi r) :
    conjugation F K L hquad e r (torusUnit F K L hquad e r x:E)*
      (torusUnit F K L hquad e r x:E)=1 := by
  have hx := (FiniteFrobeniusPowerTransformR3.unitary_periodic_iff F L r x.val).mp x.property
  rw [ho.neg_one_pow,sub_neg_eq_add,zpow_add,zpow_one,← Nat.cast_pow,zpow_natCast] at hx
  apply Subtype.ext
  change (conjugation F K L hquad e r (torusUnit F K L hquad e r x:E):L)*
    ((torusUnit F K L hquad e r x:E):L)=1
  rw [conjugation_val,torusUnit_val]
  exact congrArg (fun u : Lˣ => (u:L)) hx

def embedding (ho : Odd r) : fixedTorus phi r →* normOne F K L hquad e r where
  toFun x := ⟨torusUnit F K L hquad e r x,torusUnit_norm F K L hquad e r ho x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

theorem embedding_injective (ho : Odd r) : Function.Injective (embedding F K L hquad e r ho) := by
  intro x y hxy
  apply Subtype.ext
  apply Units.ext
  have hh := congrArg (fun u : normOne F K L hquad e r => ((u.val:E):L)) hxy
  change ((torusUnit F K L hquad e r x:E):L)=((torusUnit F K L hquad e r y:E):L) at hh
  simpa only [torusUnit_val] using hh

theorem action_isometry (ho : Odd r) (x : fixedTorus phi r) (v w : E) :
    form F K L hquad e r ((torusUnit F K L hquad e r x:E)*v)
      ((torusUnit F K L hquad e r x:E)*w)=form F K L hquad e r v w :=
  multiplication_isometry F K L hquad e r (embedding F K L hquad e r ho x) v w

def regular (hr : 0<r) : fixedTorus phi r →* Matrix.GeneralLinearGroup (Fin r) K :=
  (FiniteFieldMatrixCarrier.regular (basis F K L hquad e r hr)).comp (torusUnit F K L hquad e r)

theorem regular_injective (hr : 0<r) : Function.Injective (regular F K L hquad e r hr) := by
  intro x y hxy
  have hunit := FiniteFieldMatrixCarrier.regular_injective (basis F K L hquad e r hr) hxy
  apply Subtype.ext
  apply Units.ext
  have hh := congrArg (fun u : Eˣ => ((u:E):L)) hunit
  simpa only [torusUnit_val] using hh

theorem regular_determinant (hr : 0<r) (x : fixedTorus phi r) :
    (Matrix.GeneralLinearGroup.det (regular F K L hquad e r hr x):K)=
      Algebra.norm K (torusUnit F K L hquad e r x:E) :=
  FiniteFieldMatrixCarrier.regular_det (basis F K L hquad e r hr) _

end Feit.OddUnitaryTorusActionR6

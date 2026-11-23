import Feit.FiniteFrobeniusFixedFieldR6
import Feit.QuadraticScalarFrobeniusR6

/-! The actual degree-r field over the embedded quadratic field in the same
closure L, with the q^r involution. For odd r its restriction to K is the
original quadratic Frobenius. No Hermitian standardization is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryTorusFieldR6
open QuadraticFiniteFieldTraceOneR2

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

abbrev carrier (r : ℕ) : Type _ := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact ↥(FiniteFrobeniusFixedFieldR6.field K L r)

variable (r : ℕ)

instance carrierAlgebra : Algebra K (carrier F K L hquad e r) := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  change Algebra K ↥(FiniteFrobeniusFixedFieldR6.field K L r)
  infer_instance

theorem coe_algebraMap (x : K) : ((algebraMap K (carrier F K L hquad e r) x : carrier F K L hquad e r):L)=e x := rfl

theorem pow_card (x : carrier F K L hquad e r) :
    (x:L)^(Nat.card F^(2*r))=(x:L) := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  have hx := (FiniteFrobeniusFixedFieldR6.mem_field_iff K L r (x:L)).mp x.property
  simpa only [card_eq F K hquad,pow_mul] using hx

private def conjugateValue (x : carrier F K L hquad e r) : carrier F K L hquad e r := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact ⟨(FiniteFrobeniusFixedFieldR6.frobenius F L^r) (x:L),by
    apply (FiniteFrobeniusFixedFieldR6.mem_field_iff K L r _).mpr
    rw [← map_pow]
    exact congrArg (FiniteFrobeniusFixedFieldR6.frobenius F L^r)
      ((FiniteFrobeniusFixedFieldR6.mem_field_iff K L r _).mp x.property)⟩

private theorem conjugateValue_involutive : Function.Involutive (conjugateValue F K L hquad e r) := by
  intro x
  apply Subtype.ext
  change (FiniteFrobeniusFixedFieldR6.frobenius F L^r)
    ((FiniteFrobeniusFixedFieldR6.frobenius F L^r) (x:L))=(x:L)
  rw [← AlgEquiv.mul_apply,← pow_add,FiniteFrobeniusFixedFieldR6.frobenius_pow_apply]
  simpa only [two_mul] using pow_card F K L hquad e r x

def conjugation : carrier F K L hquad e r ≃+* carrier F K L hquad e r where
  toFun := conjugateValue F K L hquad e r
  invFun := conjugateValue F K L hquad e r
  left_inv := conjugateValue_involutive F K L hquad e r
  right_inv := conjugateValue_involutive F K L hquad e r
  map_mul' x y := Subtype.ext (map_mul (FiniteFrobeniusFixedFieldR6.frobenius F L^r) (x:L) (y:L))
  map_add' x y := Subtype.ext (map_add (FiniteFrobeniusFixedFieldR6.frobenius F L^r) (x:L) (y:L))

theorem conjugation_val (x : carrier F K L hquad e r) :
    (conjugation F K L hquad e r x:L)=(x:L)^(Nat.card F^r) :=
  FiniteFrobeniusFixedFieldR6.frobenius_pow_apply F L r (x:L)

theorem conjugation_involutive : Function.Involutive (conjugation F K L hquad e r) :=
  conjugateValue_involutive F K L hquad e r

private theorem frobenius_embedded (x : K) :
    (FiniteFrobeniusFixedFieldR6.frobenius F L^r) (e x)=e ((sigma F K hquad^r) x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',AlgEquiv.mul_apply,pow_succ',AlgEquiv.mul_apply,ih,
      FiniteFrobeniusFixedFieldR6.frobenius_apply,sigma_apply,map_pow]

include hquad in
theorem conjugation_algebraMap (ho : Odd r) (x : K) :
    conjugation F K L hquad e r (algebraMap K (carrier F K L hquad e r) x)=
      algebraMap K (carrier F K L hquad e r) (sigma F K hquad x) := by
  have hs : sigma F K hquad^2=1 := by
    ext y
    exact sigma_involutive F K hquad y
  have hp : sigma F K hquad^r=sigma F K hquad := by
    obtain ⟨t,ht⟩ := ho
    have hr : r=2*t+1 := by omega
    rw [hr,pow_add,pow_mul,hs,one_pow,pow_one,one_mul]
  apply Subtype.ext
  change (FiniteFrobeniusFixedFieldR6.frobenius F L^r) (e x)=e (sigma F K hquad x)
  rw [frobenius_embedded F K L hquad e r x,hp]

variable [IsAlgClosed L] (hr : 0<r)

include hr in
theorem finite : Finite (carrier F K L hquad e r) := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact FiniteFrobeniusFixedFieldR6.finite K L r hr

include hr in
theorem finrank : Module.finrank K (carrier F K L hquad e r)=r := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact FiniteFrobeniusFixedFieldR6.finrank K L r hr

def basis : Module.Basis (Fin r) K (carrier F K L hquad e r) := by
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact FiniteFrobeniusFixedFieldR6.basis K L r hr

end Feit.OddUnitaryTorusFieldR6

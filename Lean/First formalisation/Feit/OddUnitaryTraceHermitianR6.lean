import Feit.OddUnitaryTorusFieldR6

/-! The literal trace-Hermitian form on the odd unitary cycle field.
Sesquilinearity, Hermitian symmetry and nondegeneracy are proved from the
actual Frobenius and finite-field trace. Norm-one multiplication preserves
this form. No coordinate standardization or classification is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryTraceHermitianR6
open OddUnitaryTorusFieldR6 QuadraticFiniteFieldTraceOneR2

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (r : ℕ) (hr : 0<r)

local notation "E" => carrier F K L hquad e r
local notation "bar" => conjugation F K L hquad e r

def form (x y : E) : K := Algebra.trace K E (bar x*y)

include hr in
theorem trace_conjugation (ho : Odd r) (x : E) :
    Algebra.trace K E (bar x)=sigma F K hquad (Algebra.trace K E x) := by
  letI : Finite K := finite_extension F K hquad
  letI : Finite E := OddUnitaryTorusFieldR6.finite F K L hquad e r hr
  apply FaithfulSMul.algebraMap_injective K E
  calc
    algebraMap K E (Algebra.trace K E (bar x))=
        ∑i∈Finset.range (Module.finrank K E),(bar x)^(Nat.card K^i) :=
      FiniteField.algebraMap_trace_eq_sum_pow K E (bar x)
    _=bar (∑i∈Finset.range (Module.finrank K E),x^(Nat.card K^i)) := by simp only [map_sum,map_pow]
    _=bar (algebraMap K E (Algebra.trace K E x)) :=
      congrArg bar (FiniteField.algebraMap_trace_eq_sum_pow K E x).symm
    _=algebraMap K E (sigma F K hquad (Algebra.trace K E x)) :=
      conjugation_algebraMap F K L hquad e r ho _

theorem form_add_left (x y z : E) :
    form F K L hquad e r (x+y) z=form F K L hquad e r x z+form F K L hquad e r y z := by
  simp only [form,map_add,add_mul]

theorem form_add_right (x y z : E) :
    form F K L hquad e r x (y+z)=form F K L hquad e r x y+form F K L hquad e r x z := by
  simp only [form,mul_add,map_add]

theorem form_smul_left (ho : Odd r) (c : K) (x y : E) :
    form F K L hquad e r (c•x) y=sigma F K hquad c*form F K L hquad e r x y := by
  unfold form
  rw [Algebra.smul_def,map_mul (bar),conjugation_algebraMap F K L hquad e r ho,
    mul_assoc,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem form_smul_right (c : K) (x y : E) :
    form F K L hquad e r x (c•y)=c*form F K L hquad e r x y := by
  unfold form
  rw [Algebra.smul_def,mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul]

include hr in
theorem form_hermitian (ho : Odd r) (x y : E) :
    form F K L hquad e r y x=sigma F K hquad (form F K L hquad e r x y) := by
  unfold form
  rw [← trace_conjugation F K L hquad e r hr ho,map_mul (bar),
    conjugation_involutive F K L hquad e r]
  rw [mul_comm]

include hr in
theorem exists_form_one (x : E) (hx : x≠0) : ∃y : E,form F K L hquad e r x y=1 := by
  letI : Finite K := finite_extension F K hquad
  letI : Finite E := OddUnitaryTorusFieldR6.finite F K L hquad e r hr
  obtain ⟨z,hz⟩ := Algebra.trace_surjective K E 1
  have hb : bar x≠0 := by simpa only [map_zero] using (bar).injective.ne hx
  refine ⟨(bar x)⁻¹*z,?_⟩
  simpa only [form,← mul_assoc,mul_inv_cancel₀ hb,one_mul] using hz

include hr in
theorem form_nondegenerate_left (x : E) (hx : ∀y,form F K L hquad e r x y=0) : x=0 := by
  by_contra hne
  obtain ⟨y,hy⟩ := exists_form_one F K L hquad e r hr x hne
  exact one_ne_zero (hy.symm.trans (hx y))

include hr in
theorem form_nondegenerate_right (ho : Odd r) (y : E)
    (hy : ∀x,form F K L hquad e r x y=0) : y=0 := by
  apply form_nondegenerate_left F K L hquad e r hr y
  intro x
  rw [form_hermitian F K L hquad e r hr ho,hy,map_zero]

def normOne : Subgroup Eˣ where
  carrier := {u | bar (u:E)*(u:E)=1}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    change bar ((u:E)*(v:E))*((u:E)*(v:E))=1
    rw [map_mul]
    calc
      (bar (u:E)*bar (v:E))*((u:E)*(v:E))=(bar (u:E)*(u:E))*(bar (v:E)*(v:E)) := by ring
      _=1 := by rw [hu,hv,one_mul]
  inv_mem' := by
    intro u hu
    change bar (↑(u⁻¹):E)*(↑(u⁻¹):E)=1
    rw [Units.val_inv_eq_inv_val,map_inv₀,← mul_inv,hu,inv_one]

theorem multiplication_isometry (u : normOne F K L hquad e r) (x y : E) :
    form F K L hquad e r ((u.val:E)*x) ((u.val:E)*y)=form F K L hquad e r x y := by
  unfold form
  congr 1
  rw [map_mul]
  calc
    (bar (u.val:E)*bar x)*((u.val:E)*y)=(bar (u.val:E)*(u.val:E))*(bar x*y) := by ring
    _=bar x*y := by rw [u.property,one_mul]

end Feit.OddUnitaryTraceHermitianR6

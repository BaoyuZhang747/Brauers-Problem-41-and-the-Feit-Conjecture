import Feit.OddUnitaryTorusActionR6
import Feit.HermitianBasisGramR6

/-! The actual Gram matrix of the odd-cycle trace-Hermitian form in its
constructed Fin r basis. Nondegeneracy and preservation are proved from
the literal field trace and source torus multiplication; no standard-form
classification or supplied Gram matrix is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryTraceGramR6
open OddUnitaryTorusFieldR6 OddUnitaryTraceHermitianR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open QuadraticFiniteFieldTraceOneR2 FiniteUnitaryFixedMatricesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (r : ℕ)

local notation "E" => carrier F K L hquad e r

def sesquilinear (ho : Odd r) :
    E →ₛₗ[(sigma F K hquad).toRingEquiv.toRingHom] E →ₗ[K] K :=
  HermitianBasisGramR6.ofFunction (sigma F K hquad).toRingEquiv
    (form F K L hquad e r) (form_add_left F K L hquad e r)
    (form_smul_left F K L hquad e r ho) (form_add_right F K L hquad e r)
    (form_smul_right F K L hquad e r)

@[simp] theorem sesquilinear_apply (ho : Odd r) (x y : E) :
    sesquilinear F K L hquad e r ho x y=form F K L hquad e r x y := rfl

def gram (hr : 0<r) (ho : Odd r) : (Matrix (Fin r) (Fin r) K)ˣ :=
  HermitianBasisGramR6.gramUnit (sigma F K hquad).toRingEquiv
    (basis F K L hquad e r hr) (sesquilinear F K L hquad e r ho)
    (form_nondegenerate_right F K L hquad e r hr ho)

theorem gram_entry (hr : 0<r) (ho : Odd r) (i j : Fin r) :
    (gram F K L hquad e r hr ho).val i j=
      form F K L hquad e r (basis F K L hquad e r hr i) (basis F K L hquad e r hr j) := by
  rw [gram,HermitianBasisGramR6.gramUnit_val,HermitianBasisGramR6.gram_apply]
  rfl

theorem gram_hermitian (hr : 0<r) (ho : Odd r) :
    ((gram F K L hquad e r hr ho).val.map (sigma F K hquad)).transpose=
      (gram F K L hquad e r hr ho).val :=
  HermitianBasisGramR6.gramUnit_hermitian (sigma F K hquad).toRingEquiv
    (basis F K L hquad e r hr) (sesquilinear F K L hquad e r ho)
    (form_nondegenerate_right F K L hquad e r hr ho)
    (form_hermitian F K L hquad e r hr ho)

theorem regular_gram (hr : 0<r) (ho : Odd r)
    (x : fixedTorus (inverseFrobenius F L) r) :
    (((OddUnitaryTorusActionR6.regular F K L hquad e r hr x).val).map
        (sigma F K hquad)).transpose * (gram F K L hquad e r hr ho).val *
      (OddUnitaryTorusActionR6.regular F K L hquad e r hr x).val=
        (gram F K L hquad e r hr ho).val :=
  HermitianBasisGramR6.regular_gramUnit (sigma F K hquad).toRingEquiv
    (basis F K L hquad e r hr) (sesquilinear F K L hquad e r ho)
    (form_nondegenerate_right F K L hquad e r hr ho)
    (OddUnitaryTorusActionR6.torusUnit F K L hquad e r x)
    (OddUnitaryTorusActionR6.action_isometry F K L hquad e r ho x)

def representation (hr : 0<r) (ho : Odd r) :
    fixedTorus (inverseFrobenius F L) r →*
      unitaryGroup (sigma F K hquad).toRingEquiv (gram F K L hquad e r hr ho) :=
  (OddUnitaryTorusActionR6.regular F K L hquad e r hr).codRestrict _
    (fun x => (mem_unitaryGroup _ _ _).mpr (regular_gram F K L hquad e r hr ho x))

@[simp] theorem representation_val (hr : 0<r) (ho : Odd r)
    (x : fixedTorus (inverseFrobenius F L) r) :
    (representation F K L hquad e r hr ho x).val=
      OddUnitaryTorusActionR6.regular F K L hquad e r hr x := rfl

theorem representation_injective (hr : 0<r) (ho : Odd r) :
    Function.Injective (representation F K L hquad e r hr ho) := by
  intro x y hxy
  exact OddUnitaryTorusActionR6.regular_injective F K L hquad e r hr
    (congrArg Subtype.val hxy)

end Feit.OddUnitaryTraceGramR6

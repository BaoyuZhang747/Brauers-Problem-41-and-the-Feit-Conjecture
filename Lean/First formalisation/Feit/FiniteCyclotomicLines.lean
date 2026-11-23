import Feit.FiniteCyclotomicRealisation
import Feit.NumberFieldModularSystem

/-! Every finite-group linear character already takes values in the fixed
finite realization field: its index contains the group exponent. Both the
values and their inverses are algebraic integers, giving actual unit lines
over the ring of integers and its prime localization. -/

noncomputable section
namespace Feit
open NumberField

namespace IntegralFiniteLine
variable {F G : Type*} [Field F] [Group G] [Finite G]

omit [Finite G] in
theorem value_pow_exponent (ν : G →* Fˣ) (g : G) :
    (ν g : F) ^ Monoid.exponent G = 1 := by
  change ((Units.coeHom F).comp ν g) ^ Monoid.exponent G = 1
  rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]

theorem value_integral (ν : G →* Fˣ) (g : G) : IsIntegral ℤ (ν g : F) := by
  apply IsIntegral.of_pow (n := Monoid.exponent G)
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
  rw [value_pow_exponent]
  exact isIntegral_one

def integers (ν : G →* Fˣ) : G →* (𝓞 F)ˣ where
  toFun g :=
    { val := ⟨ν g, value_integral ν g⟩
      inv := ⟨ν g⁻¹, value_integral ν g⁻¹⟩
      val_inv := by
        apply Subtype.ext
        change (ν g : F) * (ν g⁻¹ : F) = 1
        simp
      inv_val := by
        apply Subtype.ext
        change (ν g⁻¹ : F) * (ν g : F) = 1
        simp }
  map_one' := by
    apply Units.ext
    apply Subtype.ext
    change (ν 1 : F) = 1
    simp
  map_mul' g h := by
    apply Units.ext
    apply Subtype.ext
    change (ν (g * h) : F) = (ν g : F) * (ν h : F)
    simp

@[simp] theorem integers_coe (ν : G →* Fˣ) (g : G) :
    ((integers ν g : 𝓞 F) : F) = (ν g : F) := rfl

variable [NumberField F] (P : Ideal (𝓞 F)) [P.IsPrime]

def localLine (ν : G →* Fˣ) : G →* (NumberFieldModularSystem.localRing F P)ˣ :=
  (Units.map (algebraMap (𝓞 F) (NumberFieldModularSystem.localRing F P)).toMonoidHom).comp
    (integers ν)

@[simp] theorem localLine_fraction (ν : G →* Fˣ) (g : G) :
    algebraMap (NumberFieldModularSystem.localRing F P) F (localLine P ν g :
      NumberFieldModularSystem.localRing F P) = (ν g : F) := by
  change algebraMap (NumberFieldModularSystem.localRing F P) F
    (algebraMap (𝓞 F) (NumberFieldModularSystem.localRing F P) (integers ν g : 𝓞 F)) = _
  rw [← IsScalarTower.algebraMap_apply]
  rfl

end IntegralFiniteLine

namespace FiniteCyclotomicRealisation
variable {G : Type*} [Group G] [Finite G]
  {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

omit [Finite G] in
theorem line_value_mem (ν : G →* ℂˣ) (g : G) : (ν g : ℂ) ∈ R.field :=
  R.roots_field_le (mem_cyclotomicField_of_pow_eq_one
    (IntegralFiniteLine.value_pow_exponent ν g))

def fieldLine (ν : G →* ℂˣ) : G →* R.fieldˣ where
  toFun g := Units.mk0 ⟨ν g, R.line_value_mem ν g⟩ (by
    intro h
    exact Units.ne_zero (ν g) (congrArg (fun x : R.field => (x : ℂ)) h))
  map_one' := by apply Units.ext; apply Subtype.ext; simp
  map_mul' g h := by apply Units.ext; apply Subtype.ext; simp

omit [Finite G] in
@[simp] theorem fieldLine_coe (ν : G →* ℂˣ) (g : G) :
    ((R.fieldLine ν g : R.field) : ℂ) = (ν g : ℂ) := rfl

end FiniteCyclotomicRealisation
end Feit

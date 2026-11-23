import Feit.ConductorWidthThielField
import Feit.ConductorWidthThielGalois
import Feit.ConductorWidthThielLocalSigns
import Feit.ConductorWidthSignLower

/-! The faithful binary Galois action on the literal Thiel character field,
and its actual sign eigenvalues on all character values. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Thiel
open Monomial

def signBit : QuadraticSigns →* Multiplicative (ZMod 2) where
  toFun z := Multiplicative.ofAdd (if z = 1 then 0 else 1)
  map_one' := by simp
  map_mul' z w := by
    rcases quadraticSigns_cases z with rfl | rfl <;>
      rcases quadraticSigns_cases w with rfl | rfl <;>
      simp [negativeSign_ne_one, negativeSign_mul]
    change (0 : ZMod 2) = 1 + 1
    decide

theorem signBit_coe (z : QuadraticSigns) :
    (-1 : ℂ) ^ (signBit z).toAdd.val = ((z : ℂˣ) : ℂ) := by
  rcases quadraticSigns_cases z with rfl | rfl <;>
    norm_num [signBit, negativeSign_ne_one, negativeSign]
  change (-1 : ℂ) ^ 1 = -1
  simp

variable (m : ℕ) [NeZero m]
local instance actionIndexFintype : Fintype (Index m) := Fintype.ofFinite _

def signLinear (ε : Sign m) : TwoTorsionSpace ((ZMod m)ˣ) →ₗ[ZMod 2] ZMod 2 :=
  (signBit.comp ε).toAdditiveLeft.toZModLinearMap 2

theorem signLinear_coe (ε : Sign m) (a : TwoTorsionSpace ((ZMod m)ˣ)) :
    (-1 : ℂ) ^ (signLinear m ε a).val = ((ε a.toMul : ℂˣ) : ℂ) :=
  signBit_coe _

def ordinaryFieldEquiv : characterField (ordinary m).character ≃ₐ[ℚ] cyclotomicField m :=
  IntermediateField.equivOfEq (ordinary_characterField m)

def ordinaryPowerAction : Multiplicative (TwoTorsionSpace ((ZMod m)ˣ)) →*
    (characterField (ordinary m).character ≃ₐ[ℚ] characterField (ordinary m).character) :=
  (AlgEquiv.autCongr (ordinaryFieldEquiv m).symm).toMonoidHom.comp
    ((powerAction m).comp ((twoTorsion ((ZMod m)ˣ)).subtype.comp
      { toFun := fun a => a.toAdd.toMul
        map_one' := rfl
        map_mul' := fun _ _ => rfl }))

theorem ordinaryPowerAction_injective : Function.Injective (ordinaryPowerAction m) := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  exact powerAction_injective m ((AlgEquiv.autCongr (ordinaryFieldEquiv m).symm).injective hab)

theorem powerAction_phase (a : (ZMod m)ˣ) (k : ZMod m) :
    (powerAction m a ⟨phase m k, phase_mem m k⟩ : ℂ) = phase m (k * (a : ZMod m)) := by
  rw [powerAction_complex_root m a _ (phase_pow_eq_one m k)]
  have h := (phaseAddChar m).map_nsmul_eq_pow (a : ZMod m).val k
  change phase m ((a : ZMod m).val • k) = phase m k ^ (a : ZMod m).val at h
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val] at h
  simpa only [mul_comm] using h.symm

theorem powerAction_sign (a : (ZMod m)ˣ) (δ : QuadraticSigns) :
    (powerAction m a ⟨((δ : ℂˣ) : ℂ),
      (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField m) (quadraticSign_mem_bot δ)⟩ : ℂ) =
        ((δ : ℂˣ) : ℂ) := by
  rcases quadraticSigns_cases δ with rfl | rfl
  · change (powerAction m a (1 : cyclotomicField m) : ℂ) = 1
    simp
  · change (powerAction m a (-1 : cyclotomicField m) : ℂ) = -1
    simp

theorem powerAction_fourier (b : Index m) (k : ZMod m) (ε : Sign m) :
    (powerAction m b.val ⟨fourier m k ε, fourier_mem_cyclotomic m k ε⟩ : ℂ) =
      ((ε b : ℂˣ) : ℂ) * fourier m k ε := by
  have hs : (⟨fourier m k ε, fourier_mem_cyclotomic m k ε⟩ : cyclotomicField m) =
      ∑ a : Index m,
        (⟨phase m (k * (a.val : ZMod m)), phase_mem m _⟩ : cyclotomicField m) *
        ⟨((ε a : ℂˣ) : ℂ),
          (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField m)
            (quadraticSign_mem_bot (ε a))⟩ := by
    apply Subtype.ext
    simp [fourier]
  rw [hs, map_sum]
  simp only [IntermediateField.coe_sum, map_mul, IntermediateField.coe_mul,
    powerAction_phase, powerAction_sign]
  rw [← fourier_mul]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  ring

theorem ordinary_value_sign_eigenvector (g : group m) :
    ∃ ε : Sign m, ∀ a : TwoTorsionSpace ((ZMod m)ˣ),
      ((ordinaryPowerAction m (Multiplicative.ofAdd a)
        ⟨(ordinary m).character g, mem_characterField _ g⟩ :
          characterField (ordinary m).character) : ℂ) =
        (-1 : ℂ) ^ (signLinear m ε a).val * (ordinary m).character g := by
  rcases all_values m g with hg | ⟨δ, k, ε, hg⟩
  · refine ⟨1, fun a => ?_⟩
    have hz : (⟨(ordinary m).character g, mem_characterField _ g⟩ :
        characterField (ordinary m).character) = 0 := Subtype.ext hg
    rw [hz, map_zero, hg, mul_zero]
    rfl
  · refine ⟨ε, fun a => ?_⟩
    change (powerAction m a.toMul.val
      ⟨(ordinary m).character g, _⟩ : ℂ) = _
    rw [signLinear_coe]
    have hx : (⟨(ordinary m).character g,
        ordinary_field_le_cyclotomic m (mem_characterField _ g)⟩ : cyclotomicField m) =
        (⟨((δ : ℂˣ) : ℂ),
          (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField m)
            (quadraticSign_mem_bot δ)⟩ : cyclotomicField m) *
        ⟨fourier m k ε, fourier_mem_cyclotomic m k ε⟩ := Subtype.ext hg
    rw [hx, map_mul]
    rw [hg]
    simp only [IntermediateField.coe_mul, powerAction_sign, powerAction_fourier]
    ring

end Feit.ConductorWidth.Thiel

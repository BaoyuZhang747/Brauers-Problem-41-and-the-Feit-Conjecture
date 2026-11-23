import Feit.ConductorWidthThielTrace
import Feit.Conductor

/-! The Fourier phase is the actual faithful cyclotomic additive character. -/

noncomputable section
namespace Feit.ConductorWidth.Thiel
open Monomial
variable (m : ℕ) [NeZero m]

theorem phase_pow (k : ZMod m) :
    phase m k = (((coefficient m (cyclotomicRoot m) : ℂˣ) : ℂ) ^ k.val) := by
  simp only [phase, cyclicAddChar_apply, map_pow, Units.val_pow_eq_pow_val]

theorem phase_add (j k : ZMod m) : phase m (j + k) = phase m j * phase m k := by
  simp only [phase, AddChar.map_add_eq_mul, map_mul, Units.val_mul]

def phaseAddChar : AddChar (ZMod m) ℂ where
  toFun := phase m
  map_zero_eq_one' := by simp [phase, AddChar.map_zero_eq_one]
  map_add_eq_mul' := phase_add m

theorem phase_injective : Function.Injective (phase m) := by
  intro a b he
  rw [phase_pow, phase_pow] at he
  apply ZMod.val_injective m
  exact (cyclotomicRoot_primitive m).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he

theorem phase_pow_eq_one (k : ZMod m) : phase m k ^ m = 1 := by
  rw [phase_pow, ← pow_mul, mul_comm k.val m, pow_mul,
    (cyclotomicRoot_primitive m).pow_eq_one, one_pow]

theorem phase_mem (k : ZMod m) : phase m k ∈ cyclotomicField m :=
  mem_cyclotomicField_of_pow_eq_one (phase_pow_eq_one m k)

end Feit.ConductorWidth.Thiel

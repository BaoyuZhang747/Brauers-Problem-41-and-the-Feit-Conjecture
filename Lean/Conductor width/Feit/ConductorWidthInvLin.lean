import Feit.ConductorWidthCoprimeLin
import Mathlib.Algebra.Module.Submodule.LinearMap

/-! Restrict actual projective operators to an actual invariant subspace,
then use coprime dimensions to linearize the original operators. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def restrictedUnit (S : Submodule ℂ V) (u : (Module.End ℂ V)ˣ)
    (hS : ∀ v, (u : Module.End ℂ V) v ∈ S ↔ v ∈ S) : (Module.End ℂ S)ˣ where
  val := (u : Module.End ℂ V).restrict (fun v hv => (hS v).mpr hv)
  inv := (u⁻¹ : (Module.End ℂ V)ˣ).val.restrict (fun v hv =>
    (hS _).mp (by simpa only [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] using hv))
  val_inv := by
    ext v
    change (u : Module.End ℂ V) ((u⁻¹ : (Module.End ℂ V)ˣ).val v.val) = v.val
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  inv_val := by
    ext v
    change (u⁻¹ : (Module.End ℂ V)ˣ).val ((u : Module.End ℂ V) v.val) = v.val
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

@[simp] theorem restrictedUnit_apply (S : Submodule ℂ V) (u : (Module.End ℂ V)ˣ)
    (hS : ∀ v, (u : Module.End ℂ V) v ∈ S ↔ v ∈ S) (v : S) :
    ((restrictedUnit S u hS : Module.End ℂ S) v : V) = (u : Module.End ℂ V) v := rfl

variable {Q : Type*} [Monoid Q]

theorem restrictedUnit_one (S : Submodule ℂ V)
    (hS : ∀ v : V, (1 : Module.End ℂ V) v ∈ S ↔ v ∈ S) :
    restrictedUnit S 1 hS = 1 := by
  apply Units.ext
  ext v
  rfl

theorem restrictedUnit_factor (a : Q → Q → ℂˣ) (P : Q → (Module.End ℂ V)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y))
    (S : Submodule ℂ V) (hS : ∀ x v, (P x : Module.End ℂ V) v ∈ S ↔ v ∈ S)
    (x y : Q) :
    restrictedUnit S (P x) (hS x) * restrictedUnit S (P y) (hS y) =
      scalarUnit (a x y) * restrictedUnit S (P (x * y)) (hS (x * y)) := by
  apply Units.ext
  ext v
  change (P x : Module.End ℂ V) ((P y : Module.End ℂ V) v.val) =
    (a x y : ℂ) • (P (x * y) : Module.End ℂ V) v.val
  have he := congrArg (fun u : (Module.End ℂ V)ˣ => u.val v.val) (hP x y)
  simpa only [Units.val_mul, Module.End.mul_apply, scalarUnit_coe,
    LinearMap.smul_apply, Module.End.one_apply] using he

/-- The auxiliary projective family is derived from invariant operators,
not supplied as an independent representation or extension premise. -/
theorem exists_linearization_of_invariant_coprime [FiniteDimensional ℂ V]
    (a : Q → Q → ℂˣ) (P : Q → (Module.End ℂ V)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y))
    (hP1 : P 1 = 1) (S : Submodule ℂ V)
    (hS : ∀ x v, (P x : Module.End ℂ V) v ∈ S ↔ v ∈ S)
    (hcop : (Module.finrank ℂ V).Coprime (Module.finrank ℂ S)) :
    ∃ b : Q → ℂˣ, ∃ R : Representation ℂ Q V,
      b 1 = 1 ∧ ∀ x, R x = (b x : ℂ)⁻¹ • (P x : Module.End ℂ V) := by
  apply exists_linearization_of_coprime_factors a P
    (fun x => restrictedUnit S (P x) (hS x)) hP
    (restrictedUnit_factor a P hP S hS) hP1 ?_ hcop
  apply Units.ext
  ext v
  change (P 1 : Module.End ℂ V) v.val = v.val
  rw [hP1]
  rfl

end Feit.ConductorWidthWeil

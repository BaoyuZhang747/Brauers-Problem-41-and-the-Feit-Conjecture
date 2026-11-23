import Feit.NumberFieldModularSystem
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! A primitive root in the actual number field gives an actual primitive
unit in its ring of integers and prime localization. This supplies the
integral root required by compatible residue-root lifting. -/

noncomputable section
namespace Feit.NumberFieldPrimitiveRootUnit
open NumberField IsCyclotomicExtension NumberFieldModularSystem

variable {F : Type*} [Field F]
  {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n)

def integerUnit : (𝓞 F)ˣ :=
  (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit

theorem integerUnit_primitive : IsPrimitiveRoot (integerUnit hζ) n :=
  hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne n)

@[simp] theorem integerUnit_fraction : ((integerUnit hζ : 𝓞 F) : F) = ζ := rfl

variable [NumberField F] (P : Ideal (𝓞 F)) [P.IsPrime]

def localUnit : (localRing F P)ˣ :=
  Units.map (algebraMap (𝓞 F) (localRing F P)).toMonoidHom (integerUnit hζ)

@[simp] theorem localUnit_fraction :
    algebraMap (localRing F P) F (localUnit hζ P : localRing F P) = ζ := by
  change algebraMap (localRing F P) F
    (algebraMap (𝓞 F) (localRing F P) (integerUnit hζ : 𝓞 F)) = ζ
  rw [← IsScalarTower.algebraMap_apply]
  rfl

theorem localUnit_primitive : IsPrimitiveRoot (localUnit hζ P) n := by
  apply IsPrimitiveRoot.coe_units_iff.mp
  apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap (localRing F P) F)
    (by simpa only [localUnit_fraction] using hζ)
    (IsFractionRing.injective (localRing F P) F)

theorem exists_localUnit_of_cyclotomic {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ F] (hnm : n ∣ m) :
    ∃ u : (localRing F P)ˣ, IsPrimitiveRoot u n := by
  have hroot : IsPrimitiveRoot (zeta m ℚ F ^ (m / n)) n :=
    IsPrimitiveRoot.pow (NeZero.pos m) (zeta_spec m ℚ F) (Nat.div_mul_cancel hnm).symm
  exact ⟨localUnit hroot P, localUnit_primitive hroot P⟩

end Feit.NumberFieldPrimitiveRootUnit

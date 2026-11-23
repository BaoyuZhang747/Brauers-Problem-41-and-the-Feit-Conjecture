import Feit.ScalarTorusNormR3
import Mathlib.FieldTheory.Finite.Trace

/-! The constructed split-torus norm is the genuine finite-field
algebra norm on units. This identifies literal character pullback along
the two maps, without choosing a generator or a duality convention. -/

noncomputable section
namespace Feit.FiniteFieldTorusNormR3
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3 ScalarTorusNormR3
open FiniteMatrixPrimaryOrbitsR3 FiniteFrobeniusPowerTransformR3

variable (F E : Type*) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

theorem extension_period (x : Eˣ) :
    Function.IsPeriodicPt (scalarFrobenius F E) (Module.finrank F E) x := by
  change (scalarFrobenius F E)^[Module.finrank F E] x = x
  rw [linear_iterate, ← Module.natCard_eq_pow_finrank (K := F)]
  apply Units.ext
  let := Fintype.ofFinite E
  simpa only [Fintype.card_eq_nat_card, Units.val_pow_eq_pow_val] using
    FiniteField.pow_card (x : E)

def extensionUnits : Eˣ →* fixedTorus (scalarFrobenius F E) (1 * Module.finrank F E) where
  toFun x := ⟨x, by simpa only [one_mul, mem_fixedTorus] using extension_period F E x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem extensionUnits_val (x : Eˣ) : (extensionUnits F E x).val = x := rfl

def baseUnits : Fˣ →* fixedTorus (scalarFrobenius F E) 1 where
  toFun x := ⟨Units.map (algebraMap F E).toMonoidHom x, by
    change (scalarFrobenius F E)^[1] _ = _
    rw [linear_iterate, pow_one]
    apply Units.ext
    change (algebraMap F E (x : F)) ^ Nat.card F = algebraMap F E (x : F)
    rw [← map_pow]
    let := Fintype.ofFinite F
    exact congrArg (algebraMap F E)
      (by simpa only [Fintype.card_eq_nat_card] using FiniteField.pow_card (x : F))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

@[simp] theorem baseUnits_val (x : Fˣ) :
    (baseUnits F E x).val = Units.map (algebraMap F E).toMonoidHom x := rfl

theorem norm_extensionUnits (x : Eˣ) :
    norm (scalarFrobenius F E) 1 (Module.finrank F E) (extensionUnits F E x) =
      baseUnits F E (Units.map (Algebra.norm F (S := E)) x) := by
  apply Subtype.ext
  apply Units.ext
  have h := linear_norm_val F E 1 (Module.finrank F E) (extensionUnits F E x)
  simp only [pow_one, extensionUnits_val] at h
  rw [h]
  exact (FiniteField.algebraMap_norm_eq_pow_sum F E (x : E)).symm

theorem norm_comp_extensionUnits :
    (norm (scalarFrobenius F E) 1 (Module.finrank F E)).comp (extensionUnits F E) =
      (baseUnits F E).comp (Units.map (Algebra.norm F (S := E))) := by
  ext x
  exact congrArg (fun u => ((u : fixedTorus (scalarFrobenius F E) 1).val : E))
    (norm_extensionUnits F E x)

variable {C : Type*} [CommGroup C]

theorem character_pullback (χ : fixedTorus (scalarFrobenius F E) 1 →* C) :
    (inflate (scalarFrobenius F E) 1 (Module.finrank F E) χ).comp (extensionUnits F E) =
      (χ.comp (baseUnits F E)).comp (Units.map (Algebra.norm F (S := E))) := by
  unfold inflate
  rw [MonoidHom.comp_assoc, norm_comp_extensionUnits, MonoidHom.comp_assoc]

omit [Finite F] in
theorem fieldNorm_surjective :
    Function.Surjective (Units.map (Algebra.norm F (S := E))) :=
  FiniteField.unitsMap_norm_surjective F E

end Feit.FiniteFieldTorusNormR3

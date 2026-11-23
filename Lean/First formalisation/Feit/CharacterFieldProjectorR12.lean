import Feit.IsotypicCharacterProjectorR2
import Feit.CliffordScalarExtension

/-! The literal character projector over the prescribed character-value
field. Scalar extension identifies it with the proved complex projector;
commutation and idempotence are reflected through coefficient injection.
This constructs an actual operator, not a field-of-realization premise. -/
noncomputable section
namespace Feit.CharacterFieldProjectorR12
open Representation
open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G]
variable (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)

def value (g : G) : k := ⟨χ g, (characterField_le_iff.mp hχ) g⟩

@[simp] theorem value_coe (g : G) : (value k χ hχ g : ℂ) = χ g := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def operator (R : Representation k G (ι → k)) : Module.End k (ι → k) :=
  (value k χ hχ 1 / (Nat.card G : k)) •
    ∑ g : G, value k χ hχ g⁻¹ • R g

theorem coefficient_injective :
    Function.Injective (coordinateEndScalarExtension (K := k) (L := ℂ) (m := ι) k.subtype) := by
  intro A B h
  apply LinearMap.toMatrix'.injective
  ext i j
  have hm := congrArg LinearMap.toMatrix' h
  rw [toMatrix_coordinateEndScalarExtension,
    toMatrix_coordinateEndScalarExtension] at hm
  exact congrFun (congrFun hm i) j

theorem operator_extension (R : Representation k G (ι → k)) :
    coordinateEndScalarExtension k.subtype (operator k χ hχ R) =
      IsotypicCharacterProjectorR2.operator χ.realization.representation
        (coordinateScalarExtension k.subtype R) := by
  have hv (g : G) : k.subtype (value k χ hχ g) =
      χ.realization.representation.character g := by
    change χ g = χ.realization.character g
    rw [Irr.realization_character]
  unfold operator IsotypicCharacterProjectorR2.operator
  rw [coordinateEndScalarExtension_smul, map_div₀, map_natCast, hv]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [coordinateEndScalarExtension_smul, hv]
  rfl

theorem operator_commutes (R : Representation k G (ι → k)) (g : G) :
    (operator k χ hχ R).comp (R g) = (R g).comp (operator k χ hχ R) := by
  classical
  unfold operator
  simp only [LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  simp only [← Module.End.mul_eq_comp, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul]
  refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ ?_
  intro x
  change value k χ hχ x⁻¹ • R (x * g) =
    value k χ hχ (g⁻¹ * x * (g⁻¹)⁻¹)⁻¹ • R (g * (g⁻¹ * x * (g⁻¹)⁻¹))
  simp only [mul_inv_rev, inv_inv]
  rw [← mul_assoc]
  have hc : value k χ hχ (g⁻¹ * x⁻¹ * (g⁻¹)⁻¹) = value k χ hχ x⁻¹ :=
    Subtype.ext (χ.apply_conj x⁻¹ g⁻¹)
  simp only [inv_inv] at hc
  rw [hc]
  congr 1
  congr 1
  group

def intertwiner (R : Representation k G (ι → k)) : IntertwiningMap R R :=
  ⟨operator k χ hχ R, operator_commutes k χ hχ R⟩

set_option backward.isDefEq.respectTransparency false in
theorem operator_idempotent (R : Representation k G (ι → k)) :
    (operator k χ hχ R).comp (operator k χ hχ R) = operator k χ hχ R := by
  letI : IsIrreducible χ.realization.representation := χ.realization.irreducible
  let S := coordinateScalarExtension k.subtype R
  have hi := IsotypicCharacterProjectorR2.moduleOperator_idempotent
    χ.realization.representation S
  apply coefficient_injective k
  change coordinateEndScalarExtension k.subtype (operator k χ hχ R * operator k χ hχ R) = _
  rw [map_mul, operator_extension]
  apply LinearMap.ext
  intro x
  exact congrArg S.asModuleEquiv
    (LinearMap.congr_fun hi (S.asModuleEquiv.symm x))

end Feit.CharacterFieldProjectorR12

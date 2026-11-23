import Feit.IsotypicCharacterProjectorR2
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Literal finite-group convolution and its irreducible character idempotents.
The spectral identity is derived from the proved isotypic character operator. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CharacterConvolutionR11

variable {H : Type*} [Group H] [Finite H]
local instance : Fintype H := Fintype.ofFinite H

def conv (u v : H → ℂ) (x : H) : ℂ := ∑ y : H, u y * v (y⁻¹ * x)

def ofFunction (u : H → ℂ) : MonoidAlgebra ℂ H :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm u)

@[simp] theorem ofFunction_coeff (u : H → ℂ) (x : H) :
    (ofFunction u).coeff x = u x := rfl

theorem coeff_mul (u v : H → ℂ) (x : H) :
    (ofFunction u * ofFunction v).coeff x = conv u v x := by
  rw [MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  rfl

theorem ofFunction_mul (u v : H → ℂ) :
    ofFunction u * ofFunction v = ofFunction (conv u v) := by
  ext x
  exact coeff_mul u v x

/-- Trace the actual spectral operator after the representation of x. -/
theorem normalized_convolution (chi psi : Irr H) (x : H) :
    ((chi.degree : ℂ) / (Nat.card H : ℂ)) * conv chi psi x =
      if chi = psi then psi x else 0 := by
  letI : Representation.IsIrreducible chi.realization.representation :=
    chi.realization.irreducible
  letI : Representation.IsIrreducible psi.realization.representation :=
    psi.realization.irreducible
  have heq : Nonempty (Representation.Equiv chi.realization.representation
      psi.realization.representation) ↔ chi = psi := by
    simpa only [Irr.ofOrdinary_realization] using
      (Irr.ofOrdinary_eq_iff_nonempty_equiv chi.realization psi.realization).symm
  have hp := IsotypicCharacterProjectorR2.operator_on_irreducible
    chi.realization.representation psi.realization.representation
  simp only [heq] at hp
  have ht := congrArg (fun T : Module.End ℂ (Fin psi.realization.dimension → ℂ) =>
    LinearMap.trace ℂ _ (T * psi.realization.representation x)) hp
  simp only [IsotypicCharacterProjectorR2.operator, smul_mul_assoc,
    Finset.sum_mul, map_smul, map_sum, smul_eq_mul, ← map_mul] at ht
  have hs : (∑ g : H, chi g⁻¹ * psi (g * x)) = conv chi psi x := by
    unfold conv
    refine Fintype.sum_equiv (Equiv.inv H) _ _ ?_
    intro g
    simp only [Equiv.inv_apply, inv_inv]
  change (chi.realization.character 1 / (Nat.card H : ℂ)) *
    (∑ g : H, chi.realization.character g⁻¹ * psi.realization.character (g*x)) = _ at ht
  rw [chi.realization_character, psi.realization_character, Irr.apply_one, hs] at ht
  split_ifs at ht ⊢ with h
  · simp only [one_mul] at ht
    change ((chi.degree : ℂ) / (Nat.card H : ℂ)) * conv chi psi x =
      psi.realization.character x at ht
    simpa only [psi.realization_character] using ht
  · simpa only [zero_mul, map_zero] using ht

/-- Character orthogonality for the manuscript's unnormalized convolution. -/
theorem irreducible_convolution (chi psi : Irr H) (x : H) :
    conv chi psi x = if chi = psi then
      ((Nat.card H : ℂ) / (chi.degree : ℂ)) * chi x else 0 := by
  have hd : (chi.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chi.degree_pos.ne'
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := normalized_convolution chi psi x
  by_cases he : chi = psi
  · subst psi
    rw [if_pos rfl] at h ⊢
    calc
      conv chi chi x = ((Nat.card H : ℂ) / (chi.degree : ℂ)) *
          (((chi.degree : ℂ) / (Nat.card H : ℂ)) * conv chi chi x) := by
        field_simp
      _ = _ := by rw [h]
  · rw [if_neg he] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hd hn)

def idempotent (chi : Irr H) : MonoidAlgebra ℂ H :=
  ((chi.degree : ℂ) / (Nat.card H : ℂ)) • ofFunction chi

@[simp] theorem idempotent_coeff (chi : Irr H) (x : H) :
    (idempotent chi).coeff x = ((chi.degree : ℂ) / (Nat.card H : ℂ)) * chi x := rfl

theorem idempotent_mul (chi psi : Irr H) :
    idempotent chi * idempotent psi = if chi = psi then idempotent chi else 0 := by
  have hd : (chi.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chi.degree_pos.ne'
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext x
  simp only [idempotent, smul_mul_assoc, mul_smul_comm,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_mul, irreducible_convolution]
  by_cases h : chi = psi
  · subst psi
    simp only [if_pos rfl, ite_true, MonoidAlgebra.coeff_smul_apply, ofFunction_coeff, smul_eq_mul]
    field_simp
  · simp [h]

theorem character_from_idempotent (chi : Irr H) :
    ofFunction chi = ((Nat.card H : ℂ) / (chi.degree : ℂ)) • idempotent chi := by
  have hd : (chi.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chi.degree_pos.ne'
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext x
  simp only [MonoidAlgebra.coeff_smul_apply, idempotent_coeff, ofFunction_coeff, smul_eq_mul]
  field_simp

end Feit.CharacterConvolutionR11

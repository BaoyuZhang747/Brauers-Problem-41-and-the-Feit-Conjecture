import Feit.CyclotomicGalois
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! An orbit sum of a normal-basis element has precisely the prescribed
subgroup as its stabilizer. The squarefree cyclotomic normal-basis arithmetic
is supplied by a separate proved lemma, not by a field-realization input. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.FieldPeriod

variable {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
  (H : Subgroup (E ≃ₐ[ℚ] E))
local instance automorphismFintype : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite _
local instance subgroupFintype : Fintype H := Fintype.ofFinite _

def orbitSum (x : E) : E := ∑ σ : H, σ.val x

theorem orbitSum_as_indicator (x : E) :
    orbitSum H x = ∑ σ : E ≃ₐ[ℚ] E, if σ ∈ H then σ x else 0 := by
  change (∑ σ : H, σ.val x) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun σ : E ≃ₐ[ℚ] E => σ ∈ H))
    (by intro σ; simp) (fun σ => σ x)]
  rw [Finset.sum_filter]

theorem orbitSum_fixed (x : E) (γ : H) : γ.val (orbitSum H x) = orbitSum H x := by
  simp only [orbitSum, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ (fun _ => rfl)

theorem orbitSum_mem_fixedField (x : E) : orbitSum H x ∈ IntermediateField.fixedField H := by
  rw [IntermediateField.mem_fixedField_iff]
  intro γ hγ
  exact orbitSum_fixed H x ⟨γ, hγ⟩

theorem orbitSum_apply (x : E) (γ : E ≃ₐ[ℚ] E) :
    γ (orbitSum H x) =
      ∑ σ : E ≃ₐ[ℚ] E, if γ⁻¹ * σ ∈ H then σ x else 0 := by
  rw [orbitSum_as_indicator]
  simp only [map_sum, apply_ite, map_zero]
  apply Fintype.sum_equiv (Equiv.mulLeft γ)
  intro σ
  change (if σ ∈ H then γ (σ x) else 0) =
    if γ⁻¹ * (γ * σ) ∈ H then (γ * σ) x else 0
  simp only [inv_mul_cancel_left, AlgEquiv.mul_apply]

theorem orbitSum_stabilizer (x : E)
    (hlin : LinearIndependent ℚ (fun σ : E ≃ₐ[ℚ] E => σ x))
    (γ : E ≃ₐ[ℚ] E) : γ (orbitSum H x) = orbitSum H x ↔ γ ∈ H := by
  constructor
  · intro he
    have hs : (∑ σ : E ≃ₐ[ℚ] E,
        (if γ⁻¹ * σ ∈ H then (1 : ℚ) else 0) • σ x) =
        ∑ σ : E ≃ₐ[ℚ] E, (if σ ∈ H then (1 : ℚ) else 0) • σ x := by
      simpa only [ite_smul, one_smul, zero_smul] using
        (orbitSum_apply H x γ).symm.trans (he.trans (orbitSum_as_indicator H x))
    have hcoeff := (Fintype.linearIndependent_iffₛ.mp hlin) _ _ hs γ
    by_contra hn
    exact one_ne_zero (by
      simpa only [inv_mul_cancel, H.one_mem, if_true, hn, if_false] using hcoeff)
  · intro hγ
    exact orbitSum_fixed H x ⟨γ, hγ⟩

theorem adjoin_orbitSum_eq_fixedField [IsGalois ℚ E] (x : E)
    (hlin : LinearIndependent ℚ (fun σ : E ≃ₐ[ℚ] E => σ x)) :
    IntermediateField.adjoin ℚ {orbitSum H x} = IntermediateField.fixedField H := by
  have hfix : (IntermediateField.adjoin ℚ {orbitSum H x}).fixingSubgroup = H := by
    ext γ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have he := IntermediateField.forall_mem_adjoin_smul_eq_self_iff
      (F := ℚ) (E := E) (S := {orbitSum H x}) (M := E ≃ₐ[ℚ] E) γ
    simp only [Set.mem_singleton_iff, forall_eq, AlgEquiv.smul_def] at he
    exact he.trans (orbitSum_stabilizer H x hlin γ)
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {orbitSum H x}), hfix]

end Feit.ConductorWidth.FieldPeriod

import Feit.InducedRepresentation
import Feit.NormalInductionCriterion
import Feit.ExternalTensor
import Feit.OrdinaryRealization

/-!
# Irreducibility of induction from a normal inertia subgroup

Frobenius reciprocity is an actual linear equivalence of intertwining spaces.
Combined with the proved coinduction trace and irreducible orthogonality, it
gives irreducibility when outside conjugates have distinct trace characters.
-/

noncomputable section

open scoped BigOperators Classical

namespace Feit

section Reciprocity

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (H : Subgroup G)
  (ρ : Representation ℂ H V) (σ : Representation ℂ G W)

/-- The explicit lift in restriction/coinduction reciprocity. -/
def coindFrobeniusLift (f : Representation.IntertwiningMap (σ.comp H.subtype) ρ) :
    Representation.IntertwiningMap σ (Representation.coind H.subtype ρ) where
  toLinearMap := (LinearMap.pi fun x => f.toLinearMap.comp (σ x)).codRestrict _
    (fun w h x => by
      change f (σ ((h : G) * x) w) = ρ h (f (σ x w))
      rw [map_mul, Module.End.mul_apply]
      exact congrArg (fun L : W →ₗ[ℂ] V => L (σ x w)) (f.isIntertwining' h))
  isIntertwining' g := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    funext x
    change f (σ x (σ g w)) = f (σ (x * g) w)
    rw [map_mul, Module.End.mul_apply]

/-- Evaluation at the identity in restriction/coinduction reciprocity. -/
def coindFrobeniusEvaluate
    (f : Representation.IntertwiningMap σ (Representation.coind H.subtype ρ)) :
    Representation.IntertwiningMap (σ.comp H.subtype) ρ where
  toLinearMap := (LinearMap.proj 1).comp
    ((Representation.coindV H.subtype ρ).subtype.comp f.toLinearMap)
  isIntertwining' h := by
    apply LinearMap.ext
    intro w
    change (f (σ (h : G) w)).val 1 = ρ h ((f w).val 1)
    rw [f.isIntertwining]
    change (f w).val (1 * (h : G)) = ρ h ((f w).val 1)
    simpa using (f w).property h 1

/-- Frobenius reciprocity for the actual finite induction model; the
equivalence itself does not need finiteness. -/
def coindFrobeniusEquiv :
    Representation.IntertwiningMap (σ.comp H.subtype) ρ ≃ₗ[ℂ]
      Representation.IntertwiningMap σ (Representation.coind H.subtype ρ) where
  toFun := coindFrobeniusLift H ρ σ
  invFun := coindFrobeniusEvaluate H ρ σ
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    change f (σ 1 w) = f w
    simp
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    funext x
    change (f (σ x w)).val 1 = (f w).val x
    rw [f.isIntertwining]
    change (f w).val (1 * x) = (f w).val x
    rw [one_mul]
  map_add' f k := by ext w x; rfl
  map_smul' a f := by ext w x; rfl

end Reciprocity

section NormalInduction

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [H.Normal]

local instance inductionIrredSubgroupFintype : Fintype H := Fintype.ofFinite H

omit [H.Normal] in
theorem inner_left_sum {ι : Type*} [Fintype ι] (f : ι → H → ℂ) (ψ : H → ℂ) :
    characterInnerProduct (fun h => ∑ i, f i h) ψ =
      ∑ i, characterInnerProduct (f i) ψ := by
  unfold characterInnerProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [H.Normal] in
theorem inner_left_mul (a : ℂ) (f ψ : H → ℂ) :
    characterInnerProduct (fun h => a * f h) ψ = a * characterInnerProduct f ψ := by
  unfold characterInnerProduct
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem coind_restriction_character (χ : OrdinaryIrreducibleCharacter H) :
    Representation.character ((finiteInducedRepresentation H χ.representation).comp H.subtype) =
      fun h => (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, (NormalInductionCriterion.conjugate H χ x).character h := by
  funext h
  change (finiteInducedRepresentation H χ.representation).character (h : G) = _
  rw [finiteInducedRepresentation_character]
  exact NormalInductionCriterion.induced_restriction H χ.character h

set_option backward.isDefEq.respectTransparency false in
/-- The self-intertwiner dimension is one when no outside conjugate retains
the inducing irreducible trace. -/
theorem finrank_coind_self_eq_one (χ : OrdinaryIrreducibleCharacter H)
    (hsep : ∀ x : G, x ∉ H →
      (NormalInductionCriterion.conjugate H χ x).character ≠ χ.character) :
    Module.finrank ℂ (Representation.IntertwiningMap
      (finiteInducedRepresentation H χ.representation)
      (finiteInducedRepresentation H χ.representation)) = 1 := by
  classical
  let σ := finiteInducedRepresentation H χ.representation
  have hrec := (coindFrobeniusEquiv H χ.representation σ).finrank_eq
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_one]
  change (Module.finrank ℂ (Representation.IntertwiningMap σ σ) : ℂ) = (1 : ℂ)
  rw [← hrec, ← characterInnerProduct_eq_finrank]
  change characterInnerProduct (Representation.character
    ((finiteInducedRepresentation H χ.representation).comp H.subtype)) χ.character = 1
  rw [coind_restriction_character, inner_left_mul, inner_left_sum]
  have hterm (x : G) : characterInnerProduct
      (NormalInductionCriterion.conjugate H χ x).character χ.character =
        if x ∈ H then (1 : ℂ) else 0 := by
    rw [NormalInductionCriterion.inner_irreducible]
    by_cases hx : x ∈ H
    · have he : (NormalInductionCriterion.conjugate H χ x).character = χ.character := by
        simpa using NormalInductionCriterion.conjugate_character_mul_right H χ 1 ⟨x, hx⟩
      simp [hx, he]
    · simp [hx, Ne.symm (hsep x hx)]
  simp_rw [hterm]
  have hcard : (∑ x : G, if x ∈ H then (1 : ℂ) else 0) = (Nat.card H : ℂ) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun x : G => x ∈ H) (F := inferInstance)
      _ (by simp) (fun _ => (1 : ℂ))]
    simp [Nat.card_eq_fintype_card]
  rw [hcard, inv_mul_cancel₀ (induction_denominator_ne_zero H)]

/-- Normal-subgroup induction is irreducible when the inducing irreducible
has no equal trace among conjugates outside the subgroup. -/
theorem finiteInducedRepresentation_irreducible (χ : OrdinaryIrreducibleCharacter H)
    (hsep : ∀ x : G, x ∉ H →
      (NormalInductionCriterion.conjugate H χ x).character ≠ χ.character) :
    Representation.IsIrreducible (finiteInducedRepresentation H χ.representation) := by
  have hdim := finrank_coind_self_eq_one H χ hsep
  let : Nontrivial (Representation.coindV H.subtype χ.representation) := by
    by_contra hn
    let := not_nontrivial_iff_subsingleton.mp hn
    let : Subsingleton (Representation.IntertwiningMap
        (finiteInducedRepresentation H χ.representation)
        (finiteInducedRepresentation H χ.representation)) :=
      ⟨fun f k => Representation.IntertwiningMap.ext
        (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    have hz : Module.finrank ℂ (Representation.IntertwiningMap
        (finiteInducedRepresentation H χ.representation)
        (finiteInducedRepresentation H χ.representation)) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  exact irreducible_of_finrank_intertwining_self_eq_one _ hdim

/-- An actual ordinary irreducible realizing the induction character. -/
def ordinaryInduced (χ : OrdinaryIrreducibleCharacter H)
    (hsep : ∀ x : G, x ∉ H →
      (NormalInductionCriterion.conjugate H χ x).character ≠ χ.character) :
    OrdinaryIrreducibleCharacter G := by
  letI := finiteInducedRepresentation_irreducible H χ hsep
  exact ordinaryRealization (finiteInducedRepresentation H χ.representation)

theorem ordinaryInduced_character (χ : OrdinaryIrreducibleCharacter H)
    (hsep : ∀ x : G, x ∉ H →
      (NormalInductionCriterion.conjugate H χ x).character ≠ χ.character) :
    (ordinaryInduced H χ hsep).character = inducedCharacterFunction H χ.character := by
  unfold ordinaryInduced
  rw [ordinaryRealization_character, finiteInducedRepresentation_character]
  rfl

omit [Fintype G] in
/-- A scalar restriction detects every outside conjugate whenever its
inertia is contained in the inducing subgroup. The source's central linear
character supplies this scalar restriction. -/
theorem conjugate_separation_of_scalar_inertia (χ : OrdinaryIrreducibleCharacter H)
    (C : Subgroup G) [C.Normal] (hCH : C ≤ H) (ν : C → ℂ)
    (hscalar : ∀ c : C, χ.character (Subgroup.inclusion hCH c) = (χ.degree : ℂ) * ν c)
    (hinertia : ∀ x : G,
      (∀ c : C, ν (NormalInductionCriterion.normalConjugation C x c) = ν c) → x ∈ H) :
    ∀ x : G, x ∉ H →
      (NormalInductionCriterion.conjugate H χ x).character ≠ χ.character := by
  intro x hx he
  apply hx
  apply hinertia x
  intro c
  have hc := congrFun he (Subgroup.inclusion hCH c)
  change χ.character (NormalInductionCriterion.normalConjugation H x
    (Subgroup.inclusion hCH c)) = χ.character (Subgroup.inclusion hCH c) at hc
  have hcomm : NormalInductionCriterion.normalConjugation H x (Subgroup.inclusion hCH c) =
      Subgroup.inclusion hCH (NormalInductionCriterion.normalConjugation C x c) :=
    Subtype.ext rfl
  rw [hcomm, hscalar, hscalar] at hc
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr χ.degree_pos.ne') hc

/-- The actual induced representation is irreducible under the concrete
scalar restriction and inertia hypotheses used in the normal-base step. -/
theorem finiteInducedRepresentation_irreducible_of_scalar_inertia
    (χ : OrdinaryIrreducibleCharacter H) (C : Subgroup G) [C.Normal]
    (hCH : C ≤ H) (ν : C → ℂ)
    (hscalar : ∀ c : C, χ.character (Subgroup.inclusion hCH c) = (χ.degree : ℂ) * ν c)
    (hinertia : ∀ x : G,
      (∀ c : C, ν (NormalInductionCriterion.normalConjugation C x c) = ν c) → x ∈ H) :
    Representation.IsIrreducible (finiteInducedRepresentation H χ.representation) :=
  finiteInducedRepresentation_irreducible H χ
    (conjugate_separation_of_scalar_inertia H χ C hCH ν hscalar hinertia)

end NormalInduction

end Feit

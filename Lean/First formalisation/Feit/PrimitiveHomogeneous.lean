import Feit.PrimitiveConvention
import Feit.NormalInductionCriterion
import Feit.IsotypicCharacter

/-!
# Primitive characters restrict homogeneously to normal subgroups

The single explicit literature input is the surjectivity direction of
Isaacs, Character Theory of Finite Groups, Theorem 6.11(b), printed pp.82–83:
an actual irreducible lying above a prescribed normal constituent is induced
from an actual irreducible of that constituent's literal inertia subgroup.
This is a theorem parameter, not a custom axiom or an assumed homogeneity
conclusion. Constituent existence, the primitive inertia argument, invariant
constituent isotypy, positive multiplicity and character invariance are proved.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.PrimitiveHomogeneous

open Feit.NormalInductionCriterion

section InvariantConstituent

variable {G E W : Type*} [Group G] [Finite G]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (N : Subgroup G) [N.Normal]
  (ρ : Representation ℂ N E) (σ : Representation ℂ G W)

/-- Transport a normal intertwiner using an actual equivalence with the
conjugate representation. No coherent projective extension is assumed. -/
def conjugatedIntertwiner (g : G)
    (A : Representation.Equiv ρ (ρ.comp (normalConjugation N g).toMonoidHom))
    (f : Representation.IntertwiningMap ρ (σ.comp N.subtype)) :
    Representation.IntertwiningMap ρ (σ.comp N.subtype) where
  toLinearMap := (σ g).comp (f.toLinearMap.comp A.toLinearMap)
  isIntertwining' n := by
    ext v
    change σ g (f (A (ρ n v))) = σ (n : G) (σ g (f (A v)))
    have hA : A (ρ n v) = ρ (normalConjugation N g n) (A v) :=
      Representation.IntertwiningMap.isIntertwining ρ
        (ρ.comp (normalConjugation N g).toMonoidHom) A.toIntertwiningMap n v
    rw [hA, f.isIntertwining]
    change σ g (σ (g⁻¹ * (n : G) * g) (f (A v))) = _
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    simp [mul_assoc]

omit [Finite G] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
theorem evaluation_range_stable
    (h : ∀ g : G, Nonempty
      (Representation.Equiv ρ (ρ.comp (normalConjugation N g).toMonoidHom)))
    (g : G) (w : W)
    (hw : w ∈ LinearMap.range (isotypicEvaluation ρ (σ.comp N.subtype))) :
    σ g w ∈ LinearMap.range (isotypicEvaluation ρ (σ.comp N.subtype)) := by
  obtain ⟨A⟩ := h g
  obtain ⟨t, rfl⟩ := hw
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    refine ⟨TensorProduct.tmul ℂ (conjugatedIntertwiner N ρ σ g A f)
      (A.toLinearEquiv.symm v), ?_⟩
    change σ g (f (A (A.toLinearEquiv.symm v))) = σ g (f v)
    exact congrArg (fun x => σ g (f x)) (A.toLinearEquiv.apply_symm_apply v)
  | add x y hx hy =>
    simpa only [map_add] using
      (LinearMap.range (isotypicEvaluation ρ (σ.comp N.subtype))).add_mem hx hy

def invariantEvaluationImage
    (h : ∀ g : G, Nonempty
      (Representation.Equiv ρ (ρ.comp (normalConjugation N g).toMonoidHom))) :
    Subrepresentation σ where
  toSubmodule := LinearMap.range (isotypicEvaluation ρ (σ.comp N.subtype))
  apply_mem_toSubmodule := evaluation_range_stable N ρ σ h

omit [Finite G] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
theorem invariant_evaluation_surjective [Representation.IsIrreducible σ]
    (h : ∀ g : G, Nonempty
      (Representation.Equiv ρ (ρ.comp (normalConjugation N g).toMonoidHom)))
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Function.Surjective (isotypicEvaluation ρ (σ.comp N.subtype)) := by
  have hne : invariantEvaluationImage N ρ σ h ≠ ⊥ := by
    obtain ⟨f, hf⟩ := hAbove
    intro hbot
    apply hf
    ext v
    have hmem : f v ∈ invariantEvaluationImage N ρ σ h :=
      ⟨TensorProduct.tmul ℂ f v, rfl⟩
    rw [hbot] at hmem
    exact hmem
  have htop := (eq_bot_or_eq_top (invariantEvaluationImage N ρ σ h)).resolve_left hne
  intro w
  have hmem : w ∈ invariantEvaluationImage N ρ σ h := by rw [htop]; trivial
  exact hmem

/-- An invariant actual constituent forces homogeneous restriction, by the
actual evaluation image and semisimple isotypic decomposition. -/
theorem homogeneous_of_invariant_constituent
    (χ : OrdinaryIrreducibleCharacter G) (θ : OrdinaryIrreducibleCharacter N)
    (hAbove : ∃ f : Representation.IntertwiningMap θ.representation
      (χ.representation.comp N.subtype), f ≠ 0)
    (hinv : ∀ g : G, ∀ n : N, θ.character (normalConjugation N g n) = θ.character n) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible θ.representation := θ.irreducible
  have he : ∀ g : G, Nonempty (Representation.Equiv θ.representation
      (θ.representation.comp (normalConjugation N g).toMonoidHom)) := by
    intro g
    apply nonempty_representationEquiv_of_character_eq_of_irreducible_left
    funext n
    exact (hinv g n).symm
  have hs := invariant_evaluation_surjective N θ.representation χ.representation he hAbove
  have hi := isIsotypicOfType_of_evaluation_surjective θ.representation
    (χ.representation.comp N.subtype) hs
  obtain ⟨m, hm⟩ := exists_character_multiple_of_isIsotypicOfType θ.representation
    (χ.representation.comp N.subtype) hi
  have hp : 0 < m := by
    by_contra hn
    have hz : m = 0 := Nat.eq_zero_of_not_pos hn
    have h1 := congrFun hm 1
    change χ.character (1 : G) = (m : ℂ) * θ.character (1 : N) at h1
    rw [hz, Nat.cast_zero, zero_mul, χ.character_one] at h1
    have hdeg : χ.degree = 0 := Nat.cast_eq_zero.mp h1
    exact χ.degree_pos.ne' hdeg
  exact ⟨m, hp, fun n => congrFun hm n⟩

end InvariantConstituent

section Inertia

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
  (θ : OrdinaryIrreducibleCharacter N)

/-- The inertia subgroup is defined by equality of literal character values. -/
def inertia : Subgroup G where
  carrier := {g | ∀ n : N, θ.character (normalConjugation N g n) = θ.character n}
  one_mem' n := by rw [normalConjugation_one]
  mul_mem' hx hy n := by rw [← normalConjugation_comp, hy, hx]
  inv_mem' {g} hg n := by
    have h := hg (normalConjugation N g⁻¹ n)
    rw [normalConjugation_comp, inv_mul_cancel, normalConjugation_one] at h
    exact h.symm

theorem normal_le_inertia : N ≤ inertia N θ := by
  intro g hg n
  change θ.character ((⟨g, hg⟩ : N)⁻¹ * n * ⟨g, hg⟩) = θ.character n
  simpa only [inv_inv] using θ.character_conj n (⟨g, hg⟩ : N)⁻¹

/-- Explicit classical input: the surjectivity consequence of Isaacs6.11(b).
Its output is an actual irreducible character on the literal inertia group,
with the already defined finite-sum induction formula. It contains no
primitive, homogeneous restriction, descent, or character-field assertion. -/
def CliffordInertiaInductionInput [Finite G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal]
    (χ : OrdinaryIrreducibleCharacter G) (θ : OrdinaryIrreducibleCharacter N),
    (∃ f : Representation.IntertwiningMap θ.representation
      (χ.representation.comp N.subtype), f ≠ 0) →
    ∃ ψ : OrdinaryIrreducibleCharacter (inertia N θ),
      χ.character = inducedCharacterFunction (inertia N θ) ψ.character

variable [Finite G]

theorem inertia_eq_top_of_primitive (hClifford : CliffordInertiaInductionInput (G := G))
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive)
    (hAbove : ∃ f : Representation.IntertwiningMap θ.representation
      (χ.representation.comp N.subtype), f ≠ 0) : inertia N θ = ⊤ := by
  by_contra hproper
  obtain ⟨ψ, hψ⟩ := hClifford N χ θ hAbove
  exact hp ⟨inertia N θ, hproper, ψ, hψ⟩

/-- The primitive restriction theorem, conditional only on the explicit
published inertia-induction theorem above. All remaining steps are proved. -/
theorem restriction_homogeneous_of_primitive
    (hClifford : CliffordInertiaInductionInput (G := G))
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) :
    ∃ θ : OrdinaryIrreducibleCharacter N, ∃ m : ℕ, 0 < m ∧
      (∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n) ∧
      (∀ g : G, ∀ n : N, θ.character (normalConjugation N g n) = θ.character n) := by
  let : Nonempty (Fin χ.dimension) := ⟨⟨0, χ.degree_pos⟩⟩
  obtain ⟨θ, f, hf⟩ := exists_ordinary_irreducible_intertwiner (χ.representation.comp N.subtype)
  have ht := inertia_eq_top_of_primitive N θ hClifford χ hp ⟨f, hf⟩
  have hi : ∀ g : G, ∀ n : N,
      θ.character (normalConjugation N g n) = θ.character n := by
    intro g
    have hg : g ∈ inertia N θ := by rw [ht]; trivial
    exact hg
  obtain ⟨m, hm, hchar⟩ := homogeneous_of_invariant_constituent N χ θ ⟨f, hf⟩ hi
  exact ⟨θ, m, hm, hchar, hi⟩

end Inertia
end Feit.PrimitiveHomogeneous

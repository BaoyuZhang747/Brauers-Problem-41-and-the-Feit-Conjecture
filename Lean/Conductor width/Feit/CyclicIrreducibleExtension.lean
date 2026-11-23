import Feit.CyclicIrreducibleExtensionScalar
import Feit.CyclicExtensionCharacters
import Feit.CharacterHom

/-!
# Ordinary irreducible extension over a cyclic quotient

An actual invariant irreducible complex representation of a normal subgroup
extends on its original vector space. Character invariance supplies the
generator intertwiner; Schur's lemma and a complex scalar root correct its
power. The checked nonsplit cyclic-quotient construction supplies the homomorphism.
Irreducibility follows from the exact irreducible normal restriction.
-/

noncomputable section
namespace Feit.CyclicIrreducibleExtension

variable {A V : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N : Subgroup A) [N.Normal]

/-- An irreducible restriction forces the whole representation irreducible. -/
theorem irreducible_of_restriction (R : Representation ℂ A V)
    [Representation.IsIrreducible (R.comp N.subtype)] : Representation.IsIrreducible R := by
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := ?_ }
  · refine ⟨⊥, ⊤, ?_⟩
    intro h
    have hsub := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top hsub
  · intro T
    let TN : Subrepresentation (R.comp N.subtype) :=
      ⟨T.toSubmodule, fun n => T.apply_mem_toSubmodule (n : A)⟩
    rcases eq_bot_or_eq_top TN with hb | ht
    · left
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (fun S : Subrepresentation (R.comp N.subtype) => S.toSubmodule) hb
    · right
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (fun S : Subrepresentation (R.comp N.subtype) => S.toSubmodule) ht

/-- Actual character invariance supplies a generator conjugation intertwiner. -/
theorem exists_generator_intertwiner (ρ : Representation ℂ N V)
    [Representation.IsIrreducible ρ] (a : A)
    (hinv : ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n) :
    ∃ t : (Module.End ℂ V)ˣ,
      ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
        (MulAut.conj t).toMonoidHom.comp ρ.asGroupHom := by
  have hchar : ρ.character = Representation.character (ρ.comp (conjugationAction N a).toMonoidHom) := by
    funext n
    exact (hinv n).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    ρ (ρ.comp (conjugationAction N a).toMonoidHom) hchar
  let t := LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  refine ⟨t, ?_⟩
  apply MonoidHom.ext
  intro n
  apply Units.ext
  apply LinearMap.ext
  intro v
  change ρ (conjugationAction N a n) v =
    e.toLinearEquiv (ρ n (e.toLinearEquiv.symm v))
  have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' n)
    (e.toLinearEquiv.symm v)
  change e.toLinearEquiv (ρ n (e.toLinearEquiv.symm v)) =
    ρ (conjugationAction N a n) (e.toLinearEquiv (e.toLinearEquiv.symm v)) at he
  rw [e.toLinearEquiv.apply_symm_apply] at he
  exact he.symm

/-- Extension on the same actual vector space over a finite cyclic quotient. -/
theorem exists_representation [IsCyclic (A ⧸ N)]
    (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
    (hinv : ∀ a : A, ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n) :
    ∃ R : Representation ℂ A V,
      R.comp N.subtype = ρ ∧ Representation.IsIrreducible R := by
  obtain ⟨q, hq⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := A ⧸ N)).mp inferInstance
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective N q
  have hgen : Subgroup.zpowers (QuotientGroup.mk' N a) = ⊤ := ha ▸ hq
  obtain ⟨t, ht⟩ := exists_generator_intertwiner N ρ a (hinv a)
  obtain ⟨s, hs, hpow⟩ := exists_corrected_generator N ρ a t ht
    (orderOf_pos (QuotientGroup.mk' N a))
  let F := CyclicQuotientActionExtension.extend N a ρ.asGroupHom s hs hgen hpow
  let R : Representation ℂ A V := (Units.coeHom (Module.End ℂ V)).comp F
  have hR : R.comp N.subtype = ρ := by
    apply MonoidHom.ext
    intro n
    change (F (n : A) : Module.End ℂ V) = ρ n
    rw [show F (n : A) = ρ.asGroupHom n from
      CyclicQuotientActionExtension.extend_subgroup N a ρ.asGroupHom s hs hgen hpow n]
    rfl
  refine ⟨R, hR, ?_⟩
  letI : Representation.IsIrreducible (R.comp N.subtype) := hR ▸ inferInstance
  exact irreducible_of_restriction N R

/-- The ordinary extension has the same coordinate dimension and exact trace
restriction; it is not merely a constituent above the original character. -/
theorem exists_ordinary [IsCyclic (A ⧸ N)] (θ : OrdinaryIrreducibleCharacter N)
    (hinv : ∀ a : A, ∀ n : N, θ.character (conjugationAction N a n) = θ.character n) :
    ∃ X : OrdinaryIrreducibleCharacter A,
      X.degree = θ.degree ∧ ∀ n : N, X.character (n : A) = θ.character n := by
  letI : Nonempty (Fin θ.dimension) := ⟨⟨0, θ.degree_pos⟩⟩
  letI : Representation.IsIrreducible θ.representation := θ.irreducible
  obtain ⟨R, hR, hirr⟩ := exists_representation N θ.representation hinv
  refine ⟨⟨θ.dimension, R, hirr⟩, rfl, ?_⟩
  intro n
  have h := DFunLike.congr_fun hR n
  exact congrArg (LinearMap.trace ℂ _) h

/-- The actual character-function extension fiber is inhabited. -/
theorem nonempty_characterExtensions [IsCyclic (A ⧸ N)] (θ : Irr N)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n) :
    Nonempty (CharacterExtensions N θ) := by
  have hθ : ∀ a : A, ∀ n : N,
      θ.realization.character (conjugationAction N a n) = θ.realization.character n := by
    simpa only [Irr.realization_character] using hinv
  obtain ⟨X, _, hX⟩ := exists_ordinary N θ.realization hθ
  refine ⟨⟨Irr.ofOrdinary X, fun n => ?_⟩⟩
  exact (hX n).trans (congrFun θ.realization_character n)

end Feit.CyclicIrreducibleExtension

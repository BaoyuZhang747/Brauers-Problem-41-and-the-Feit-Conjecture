import Feit.SimpleClassesAboveTwists
import Feit.ModularExtensionLineFree

/-! A returning quotient-line twist of an actual simple class with simple
normal restriction is trivial, by the proved operator-level Schur argument.
This lemma has no cyclic quotient or modular trace hypothesis. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation WreathTensor

universe u
variable {K G P : Type u} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  (N : Subgroup G)

/-- The class equality supplies an actual returning equivalence; simple
normal restriction then forces the actual line to be trivial. -/
theorem line_eq_one_of_twist_eq_of_simple_restriction
    (ℓ : G →* Kˣ) (hKill : ∀ n : N, ℓ n = 1) (c : Class K G)
    [IsIrreducible ((representation K G c).comp N.subtype)]
    (hfix : twist ℓ c = c) : ℓ = 1 := by
  have e := twistEquiv ℓ c
  rw [hfix] at e
  exact ModularExtensionLineFree.line_eq_one_of_equiv N.subtype
    (representation K G c) (scalarTwist ℓ (representation K G c))
    ℓ hKill (fun _ => rfl) e

end Feit.SimpleRepresentationClasses

namespace Feit.PrimeLineGroup

variable {P H : Type*} [Group P] [Group H]

/-- A nontrivial actual line-group homomorphism out of a prime-order group
is faithful. This is a conclusion from the actual homomorphism and its order. -/
theorem injective_of_prime_card (ν : P →* H) (p : ℕ) [Fact p.Prime] [Finite P]
    (hcard : Nat.card P = p) (hne : ∃ g : P, ν g ≠ 1) : Function.Injective ν := by
  let : Fact (Nat.card P).Prime := ⟨hcard ▸ Fact.out⟩
  rcases ν.ker.eq_bot_or_eq_top_of_prime_card with hb | ht
  · exact (MonoidHom.ker_eq_bot_iff _).mp hb
  · obtain ⟨g, hg⟩ := hne
    have hm : g ∈ ν.ker := by rw [ht]; trivial
    exact (hg hm).elim

end Feit.PrimeLineGroup

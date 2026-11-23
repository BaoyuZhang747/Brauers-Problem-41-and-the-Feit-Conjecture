import Feit.SimpleClassTwistFreeRestriction

/-! Prime-order quotient lines act freely on the constructed above-class
family when its actual normal restrictions are simple. The later abelian
extension theorem supplies that simplicity from an actual extension; this
module proves the class-action and weighted divisibility step itself. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation

universe u
variable {K G V P : Type u} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [Group P] [Finite P]
  (N : Subgroup G) (ρ : Representation K N V)
  (ν : P →* (G →* Kˣ)) (hKill : ∀ (g : P) (n : N), ν g n = 1)

/-- No free-action hypothesis is supplied: a fixed class produces an actual
Schur return, which trivializes the line and hence the prime-group element. -/
theorem aboveTwist_free_of_prime_card
    (hsimple : ∀ c : Above N ρ, IsIrreducible ((representation K G c.val).comp N.subtype))
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ g : P, ν g ≠ 1) :
    ∀ (g : P) (c : Above N ρ), aboveTwist N ρ ν hKill g c = c → g = 1 := by
  intro g c hfix
  let := hsimple c
  have hc : twist (ν g) c.val = c.val := congrArg Subtype.val hfix
  have hline := line_eq_one_of_twist_eq_of_simple_restriction N (ν g) (hKill g) c.val hc
  apply PrimeLineGroup.injective_of_prime_card ν p hcard hne
  rw [map_one]
  exact hline

/-- Literal natural weights on all actual classes above the constituent have
prime-divisible total. The class action, line faithfulness and freeness have
all been constructed or proved. -/
theorem prime_dvd_weight_sum_of_simple_restrictions
    (hsimple : ∀ c : Above N ρ, IsIrreducible ((representation K G c.val).comp N.subtype))
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ g : P, ν g ≠ 1)
    (w : Above N ρ → ℕ)
    (hinv : ∀ g c, w (aboveTwist N ρ ν hKill g c) = w c) : p ∣ ∑ c, w c := by
  let := aboveAction N ρ ν hKill
  exact PrimeFreeMultiplicity.prime_dvd_sum_of_prime_card p hcard w
    (aboveTwist_free_of_prime_card N ρ ν hKill hsimple p hcard hne) hinv

end Feit.SimpleRepresentationClasses

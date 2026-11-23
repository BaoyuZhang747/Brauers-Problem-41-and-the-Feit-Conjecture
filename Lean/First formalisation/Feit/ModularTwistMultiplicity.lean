import Feit.ModularCyclicTwistFixedness
import Feit.PrimeFreeMultiplicity

/-!
# Prime-order twisting divides actual invariant multiplicity sums

A finite family consists of actual simple representations above a fixed normal
constituent. Its permutation action is witnessed by actual twist equivalences.
A prime-order line group with nontrivial restriction to the constituent inertia
then acts freely, by the proved cyclic Clifford classification, and every
invariant natural multiplicity sum is divisible by that prime.
-/

noncomputable section
namespace Feit.ModularTwistMultiplicity

open Representation WreathTensor
open scoped BigOperators

variable {K G P W : Type*} [Field K] [Group G] [Group P]
  [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal] (ρ : Representation K N W)
  (ν : P →* (G →* Kˣ))

/-- The actual restriction of the twisting line group to the fixed constituent's inertia. -/
def restrictedLines : P →* ((NormalRepresentationInertia.inertia N ρ) →* Kˣ) where
  toFun p := (ν p).comp (NormalRepresentationInertia.inertia N ρ).subtype
  map_one' := by ext g; simp
  map_mul' p q := by ext g; simp

/-- A nontrivial restriction of a prime-order line group is injective. -/
theorem restrictedLines_injective_of_prime_card (p : ℕ) [Fact p.Prime] [Finite P]
    (hcard : Nat.card P = p)
    (hne : ∃ g : P, (ν g).comp (NormalRepresentationInertia.inertia N ρ).subtype ≠ 1) :
    Function.Injective (restrictedLines N ρ ν) := by
  let : Fact (Nat.card P).Prime := ⟨hcard ▸ Fact.out⟩
  rcases (restrictedLines N ρ ν).ker.eq_bot_or_eq_top_of_prime_card with hb | ht
  · exact (MonoidHom.ker_eq_bot_iff _).mp hb
  · obtain ⟨g, hg⟩ := hne
    have hm : g ∈ (restrictedLines N ρ ν).ker := by rw [ht]; trivial
    exact (hg hm).elim

variable [IsAlgClosed K] [Finite G] [IsCyclic (G ⧸ N)] [IsIrreducible ρ]
  {J : Type*} [MulAction P J]
  (V : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, FiniteDimensional K (V j)]
  (σ : ∀ j, Representation K G (V j)) [∀ j, IsIrreducible (σ j)]

/-- The actual representation equivalences force this finite family action free;
freeness and orbit lengths are conclusions, not supplied data. -/
theorem action_free
    (hAbove : ∀ j, ∃ f : IntertwiningMap ρ ((σ j).comp N.subtype), f ≠ 0)
    (hKill : ∀ (g : P) (n : N), ν g n = 1)
    (hTwist : ∀ g j, Nonempty (Equiv (σ (g • j)) (scalarTwist (ν g) (σ j))))
    (hFaithful : Function.Injective (restrictedLines N ρ ν)) :
    ∀ (g : P) (j : J), g • j = j → g = 1 := by
  intro g j hfix
  have hE : Nonempty (Equiv (σ j) (scalarTwist (ν g) (σ j))) := by
    have transport : ∀ k : J, k = j →
        Nonempty (Equiv (σ k) (scalarTwist (ν g) (σ j))) →
        Nonempty (Equiv (σ j) (scalarTwist (ν g) (σ j))) := by
      intro k hk
      subst k
      exact id
    exact transport (g • j) hfix (hTwist g j)
  obtain ⟨E⟩ := hE
  apply hFaithful
  rw [map_one]
  exact ModularCyclicTwistFixedness.line_trivial_on_inertia_of_equiv
    N (σ j) ρ (hAbove j) (ν g) (hKill g) E

/-- The detector's prime divisibility conclusion for literal natural weights,
such as composition-factor multiplicities. -/
theorem prime_dvd_multiplicity_sum [Fintype J] [Finite P]
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ g : P, (ν g).comp (NormalRepresentationInertia.inertia N ρ).subtype ≠ 1)
    (hAbove : ∀ j, ∃ f : IntertwiningMap ρ ((σ j).comp N.subtype), f ≠ 0)
    (hKill : ∀ (g : P) (n : N), ν g n = 1)
    (hTwist : ∀ g j, Nonempty (Equiv (σ (g • j)) (scalarTwist (ν g) (σ j))))
    (w : J → ℕ) (hinv : ∀ (g : P) (j : J), w (g • j) = w j) : p ∣ ∑ j, w j := by
  apply PrimeFreeMultiplicity.prime_dvd_sum_of_prime_card p hcard w
    (action_free N ρ ν V σ hAbove hKill hTwist
      (restrictedLines_injective_of_prime_card N ρ ν p hcard hne)) hinv

end Feit.ModularTwistMultiplicity

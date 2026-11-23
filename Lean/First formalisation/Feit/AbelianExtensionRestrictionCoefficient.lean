import Feit.SimpleClassRestrictionFormula
import Feit.AboveTwistPrimeWeight
import Feit.ModularAbelianExtensionCoefficient
import Feit.ModularCyclicCoefficient

/-! Literal restriction coefficients for an actual extendible simple normal
representation and an abelian quotient. Gallagher's theorem supplies both
restriction simplicity and coefficient one. The actual quotient-line action
therefore gives prime divisibility, without cyclicity or a supplied free action.
Extension existence remains explicit here and is proved separately. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation
open scoped BigOperators

universe u
variable {K G V M P : Type u} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
  (ρ : Representation K N V) [IsIrreducible ρ]
  (π : Representation K G V) (hπ : π.comp N.subtype = ρ)
  (τ : Representation K G M)

include hπ

/-- The normal coefficient is the sum of the literal ambient JH weights of
all actual classes above the extended constituent. -/
theorem abelian_extension_coefficient_eq_sum_above :
    ModularCoefficientHom.coefficient N ρ τ =
      ∑ c : Above N ρ, compositionWeight τ c.val := by
  classical
  rw [restriction_coefficient_eq_sum N ρ τ]
  have hc (c : Class K G) :
      ModularCoefficientHom.coefficient N ρ (representation K G c) =
        if IsAbove N ρ c then 1 else 0 := by
    split_ifs with h
    · exact ModularAbelianExtensionCoefficient.coefficient_eq_one N ρ π hπ
        (representation K G c) h
    · exact ModularCyclicCoefficient.coefficient_eq_zero N (representation K G c) ρ h
  simp_rw [hc, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (compositionWeight τ)

/-- All restrictions in the above-class family are simple, as a consequence
of the actual extension and abelian quotient. -/
theorem above_restriction_irreducible_of_abelian_extension (c : Above N ρ) :
    IsIrreducible ((representation K G c.val).comp N.subtype) :=
  ModularAbelianExtensionCoefficient.restriction_irreducible N ρ π hπ
    (representation K G c.val) c.property

/-- A nontrivial prime-order quotient-line homomorphism forces divisibility
of the literal normal coefficient when its literal ambient weights return.
Freeness and coefficient one are derived from the actual modular extension. -/
theorem prime_dvd_normal_coefficient_of_abelian_extension [Group P] [Finite P]
    (ν : P →* (G →* Kˣ)) (hKill : ∀ (g : P) (n : N), ν g n = 1)
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ g : P, ν g ≠ 1)
    (hinv : ∀ g (c : Above N ρ),
      compositionWeight τ (aboveTwist N ρ ν hKill g c).val = compositionWeight τ c.val) :
    p ∣ ModularCoefficientHom.coefficient N ρ τ := by
  rw [abelian_extension_coefficient_eq_sum_above N ρ π hπ τ]
  exact prime_dvd_weight_sum_of_simple_restrictions N ρ ν hKill
    (above_restriction_irreducible_of_abelian_extension N ρ π hπ)
    p hcard hne (fun c => compositionWeight τ c.val) hinv

end Feit.SimpleRepresentationClasses

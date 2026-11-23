import Feit.SimpleClassRestrictionFormula
import Feit.SimpleClassesAboveTwists
import Feit.ModularCyclicCoefficient

/-! The actual normal restriction coefficient is the sum of ambient JH
weights over all simple classes above the prescribed constituent when the
quotient is cyclic. The finite class family and the coefficient-one statement
are both derived. Prime-action divisibility then applies to literal weights. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation
open scoped BigOperators

universe u
variable {K G V M P : Type u} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (ρ : Representation K N V) [IsIrreducible ρ] (τ : Representation K G M)

/-- The literal coefficient sum, with no supplied class coverage or
restriction multiplicity formula. -/
theorem cyclic_coefficient_eq_sum_above :
    ModularCoefficientHom.coefficient N ρ τ =
      ∑ c : Above N ρ, compositionWeight τ c.val := by
  classical
  rw [restriction_coefficient_eq_sum N ρ τ]
  have hc (c : Class K G) :
      ModularCoefficientHom.coefficient N ρ (representation K G c) =
        if IsAbove N ρ c then 1 else 0 := by
    split_ifs with h
    · exact ModularCyclicCoefficient.coefficient_eq_one N (representation K G c) ρ h
    · exact ModularCyclicCoefficient.coefficient_eq_zero N (representation K G c) ρ h
  simp_rw [hc, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (compositionWeight τ)

/-- A nontrivial prime-order inertia line group forces divisibility of the
actual normal coefficient whenever its actual ambient JH weights are invariant. -/
theorem prime_dvd_normal_coefficient [Group P] [Finite P]
    (ν : P →* (G →* Kˣ)) (hKill : ∀ (g : P) (n : N), ν g n = 1)
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ g : P, (ν g).comp (NormalRepresentationInertia.inertia N ρ).subtype ≠ 1)
    (hinv : ∀ g (c : Above N ρ),
      compositionWeight τ (aboveTwist N ρ ν hKill g c).val = compositionWeight τ c.val) :
    p ∣ ModularCoefficientHom.coefficient N ρ τ := by
  rw [cyclic_coefficient_eq_sum_above N ρ τ]
  exact prime_dvd_weight_sum N ρ ν hKill p hcard hne
    (fun c => compositionWeight τ c.val) hinv

end Feit.SimpleRepresentationClasses

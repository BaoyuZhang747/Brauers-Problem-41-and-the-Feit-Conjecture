import Feit.AbelianExtensionRestrictionCoefficient
import Feit.SplittingInertiaTwistWeights

/-! Actual stable-lattice inertia returns force divisibility of the actual
normal reduction coefficient for an abelian quotient and an actual extended
simple constituent. No simple-restriction, weight invariance, multiplicity-one,
or free-action premise is supplied. -/

noncomputable section
namespace Feit.StableIntegralLattice

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open SimpleRepresentationClasses

universe u
variable {O F k E G V W P : Type u} [CommRing O] [IsDomain O] [Field F] [Field k]
  [Field E] [IsAlgClosed E] [Algebra O F] [Algebra O k] [Algebra k E]
  [Group G] [Finite G] [Group P] [Finite P]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [FiniteDimensional F V] {ρ : Representation F G V}
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem prime_dvd_splittingReductionCoefficient_of_abelian_extension
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (π : Representation E G W) (hπ : π.comp N.subtype = Φ)
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ)
    (ν : P →* (G →* Eˣ)) (hKill : ∀ (a : P) (n : N), ν a n = 1)
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ a : P, ν a ≠ 1)
    (ℓ : P → (G →* Oˣ)) (hred : ∀ a, extendedResidueLine (k := k) (E := E) (ℓ a) = ν a)
    (α : P → (O ≃+* O)) (γ : P → (F ≃+* F))
    (hOF : ∀ a r, γ a (algebraMap O F r) = algebraMap O F (α a r))
    (hfix : ∀ a r, algebraMap O k (α a r) = algebraMap O k r)
    (e : ∀ a, V ≃ₛₗ[RingHomClass.toRingHom (γ a)] V)
    (he : ∀ a g x, e a (ρ g x) = algebraMap O F (ℓ a g : O) • ρ g (e a x)) :
    p ∣ ModularCoefficientHom.coefficient N Φ (L.splittingReduction k E) := by
  apply prime_dvd_normal_coefficient_of_abelian_extension N Φ π hπ
    (L.splittingReduction k E) ν hKill p hcard hne
  intro a c
  change compositionWeight (L.splittingReduction k E) (twist (ν a) c.val) =
    compositionWeight (L.splittingReduction k E) c.val
  rw [← hred a]
  exact L.splittingCompositionWeight_inertia_return system h (ℓ a) (α a) (γ a)
    (hOF a) (hfix a) (e a) (he a) c.val

end Feit.StableIntegralLattice

import Feit.LatticeInertiaReturns
import Feit.SimpleClassTwistWeights
import Feit.CyclicRestrictionCoefficient

/-!
# Actual inertia returns give invariant composition weights

The input is a compatible fraction/integral coefficient automorphism, trivial
on residue coefficients, and an actual semilinear return intertwiner with an
integral unit-valued line. Actual lattice transport, Serre's narrow lattice
independence input, and actual simultaneous-twist transport derive invariance
of every simple-class weight. The prime divisibility endpoint then uses the
proved cyclic Clifford classification and actual restriction coefficient sum.
No weight invariance or detector conclusion is supplied as an input.
-/

noncomputable section
namespace Feit.StableIntegralLattice

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open SimpleRepresentationClasses

universe u
variable {O F k G V : Type u} [CommRing O] [IsDomain O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [FiniteDimensional F V] {ρ : Representation F G V}

/-- The class weights of the actual reduction are fixed by the reduced return line. -/
theorem compositionWeight_inertia_return
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ)
    (α : O ≃+* O) (γ : F ≃+* F)
    (hOF : ∀ r : O, γ (algebraMap O F r) = algebraMap O F (α r))
    (hfix : ∀ r : O, algebraMap O k (α r) = algebraMap O k r)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (he : ∀ g x, e (ρ g x) = algebraMap O F (ℓ g : O) • ρ g (e x))
    (c : Class k G) :
    compositionWeight (L.reduction k) (twist (IntegralReduction.mapUnitLine ℓ) c) =
      compositionWeight (L.reduction k) c := by
  apply compositionWeight_invariant_of_twist_coefficients
  intro d
  have hd := L.reductionMultiplicity_inertia_return system h ℓ α γ hOF hfix e he
    (Carrier k G d)
  change compositionWeight ((L.unitTwist ℓ).reduction k) d =
    compositionWeight (L.reduction k) d at hd
  have hred : (L.unitTwist ℓ).reduction k =
      WreathTensor.scalarTwist (IntegralReduction.mapUnitLine ℓ) (L.reduction k) :=
    L.reduction_unitTwist ℓ
  rw [hred] at hd
  exact hd

/-- A prime-order family of actual residue-trivial semilinear returns forces
prime divisibility of the actual normal reduction coefficient. -/
theorem prime_dvd_reductionCoefficient_of_inertia_returns
    {W P : Type u} [AddCommGroup W] [Module k W] [Group P] [Finite P]
    [IsAlgClosed k]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (Φ : Representation k N W) [Representation.IsIrreducible Φ]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ)
    (ν : P →* (G →* kˣ)) (hKill : ∀ (a : P) (n : N), ν a n = 1)
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ a : P, (ν a).comp (NormalRepresentationInertia.inertia N Φ).subtype ≠ 1)
    (ℓ : P → (G →* Oˣ)) (hred : ∀ a, IntegralReduction.mapUnitLine (ℓ a) = ν a)
    (α : P → (O ≃+* O)) (γ : P → (F ≃+* F))
    (hOF : ∀ a r, γ a (algebraMap O F r) = algebraMap O F (α a r))
    (hfix : ∀ a r, algebraMap O k (α a r) = algebraMap O k r)
    (e : ∀ a, V ≃ₛₗ[RingHomClass.toRingHom (γ a)] V)
    (he : ∀ a g x, e a (ρ g x) = algebraMap O F (ℓ a g : O) • ρ g (e a x)) :
    p ∣ ModularCoefficientHom.coefficient N Φ (L.reduction k) := by
  apply prime_dvd_normal_coefficient N Φ (L.reduction k) ν hKill p hcard hne
  intro a c
  change compositionWeight (L.reduction k) (twist (ν a) c.val) =
    compositionWeight (L.reduction k) c.val
  rw [← hred a]
  exact L.compositionWeight_inertia_return system h (ℓ a) (α a) (γ a)
    (hOF a) (hfix a) (e a) (he a) c.val

end Feit.StableIntegralLattice

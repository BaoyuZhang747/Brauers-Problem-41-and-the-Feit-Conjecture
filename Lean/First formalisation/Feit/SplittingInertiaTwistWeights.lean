import Feit.IntegralInertiaTwistWeights
import Feit.SplittingLatticeReduction

/-! Actual inertia-return weight invariance and prime coefficient divisibility
after residue scalar extension. The original residue k may be finite; E may
be its genuine algebraic closure. Serre 32 is used only over the actual residue
field, and the proved whole-coefficient-list formula transfers its conclusion
to E. No surjectivity O→E, false algebraic closedness of k, or preservation of
individual simple factors under field extension is assumed.
-/

noncomputable section
namespace Feit.StableIntegralLattice

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open SimpleRepresentationClasses
open scoped TensorProduct

universe u
variable {O F k E G V : Type u} [CommRing O] [IsDomain O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [FiniteDimensional F V] {ρ : Representation F G V}

/-- The literal line obtained by reduction to k and extension from k to E. -/
def extendedResidueLine (ℓ : G →* Oˣ) : G →* Eˣ :=
  IntegralReduction.mapUnitLine (k := E) (IntegralReduction.mapUnitLine (k := k) ℓ)

omit [IsDomain O] [Finite G] [FiniteDimensional F V] in
theorem splittingReduction_unitTwist (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ) :
    (L.unitTwist ℓ).splittingReduction k E =
      WreathTensor.scalarTwist (extendedResidueLine (k := k) (E := E) ℓ)
        (L.splittingReduction k E) := by
  exact (congrArg
    (fun r : Representation k G (k ⊗[O] L.toSubrepresentation.toSubmodule) =>
      IntegralReduction.baseChange (k := E) r)
    (L.reduction_unitTwist (k := k) ℓ)).trans
      (IntegralReduction.baseChange_unitTwist
        (IntegralReduction.mapUnitLine (k := k) ℓ) (L.reduction k))

theorem splittingReductionMultiplicity_inertia_return
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ)
    (α : O ≃+* O) (γ : F ≃+* F)
    (hOF : ∀ r : O, γ (algebraMap O F r) = algebraMap O F (α r))
    (hfix : ∀ r : O, algebraMap O k (α r) = algebraMap O k r)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (he : ∀ g x, e (ρ g x) = algebraMap O F (ℓ g : O) • ρ g (e x))
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T] :
    (L.unitTwist ℓ).splittingReductionMultiplicity (k := k) (E := E) T =
      L.splittingReductionMultiplicity (k := k) (E := E) T := by
  apply ModularScalarExtension.multiplicity_baseChange_eq_of_classes (E := E) T
    ((L.unitTwist ℓ).reduction k) (L.reduction k)
  intro c
  exact L.reductionMultiplicity_inertia_return system h ℓ α γ hOF hfix e he (Carrier k G c)

/-- Actual simple-class weights over E are invariant under the extended
residue return line. Algebraic closedness of either residue field is unnecessary here. -/
theorem splittingCompositionWeight_inertia_return
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ)
    (α : O ≃+* O) (γ : F ≃+* F)
    (hOF : ∀ r : O, γ (algebraMap O F r) = algebraMap O F (α r))
    (hfix : ∀ r : O, algebraMap O k (α r) = algebraMap O k r)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (he : ∀ g x, e (ρ g x) = algebraMap O F (ℓ g : O) • ρ g (e x))
    (c : Class E G) :
    compositionWeight (L.splittingReduction k E)
        (twist (extendedResidueLine (k := k) (E := E) ℓ) c) =
      compositionWeight (L.splittingReduction k E) c := by
  apply compositionWeight_invariant_of_twist_coefficients
  intro d
  have hd := L.splittingReductionMultiplicity_inertia_return (E := E)
    system h ℓ α γ hOF hfix e he (Carrier E G d)
  change compositionWeight ((L.unitTwist ℓ).splittingReduction k E) d =
    compositionWeight (L.splittingReduction k E) d at hd
  rw [splittingReduction_unitTwist] at hd
  exact hd

/-- The genuine splitting-field detector divisibility step. Taking
E = AlgebraicClosure k supplies IsAlgClosed without altering the actual
finite residue field or the published lattice-independence input. -/
theorem prime_dvd_splittingReductionCoefficient_of_inertia_returns
    {W P : Type u} [AddCommGroup W] [Module E W] [Group P] [Finite P]
    [IsAlgClosed E]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ)
    (ν : P →* (G →* Eˣ)) (hKill : ∀ (a : P) (n : N), ν a n = 1)
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ a : P, (ν a).comp (NormalRepresentationInertia.inertia N Φ).subtype ≠ 1)
    (ℓ : P → (G →* Oˣ)) (hred : ∀ a, extendedResidueLine (k := k) (E := E) (ℓ a) = ν a)
    (α : P → (O ≃+* O)) (γ : P → (F ≃+* F))
    (hOF : ∀ a r, γ a (algebraMap O F r) = algebraMap O F (α a r))
    (hfix : ∀ a r, algebraMap O k (α a r) = algebraMap O k r)
    (e : ∀ a, V ≃ₛₗ[RingHomClass.toRingHom (γ a)] V)
    (he : ∀ a g x, e a (ρ g x) = algebraMap O F (ℓ a g : O) • ρ g (e a x)) :
    p ∣ ModularCoefficientHom.coefficient N Φ (L.splittingReduction k E) := by
  apply prime_dvd_normal_coefficient N Φ (L.splittingReduction k E) ν hKill p hcard hne
  intro a c
  change compositionWeight (L.splittingReduction k E) (twist (ν a) c.val) =
    compositionWeight (L.splittingReduction k E) c.val
  rw [← hred a]
  exact L.splittingCompositionWeight_inertia_return system h (ℓ a) (α a) (γ a)
    (hOF a) (hfix a) (e a) (he a) c.val

end Feit.StableIntegralLattice

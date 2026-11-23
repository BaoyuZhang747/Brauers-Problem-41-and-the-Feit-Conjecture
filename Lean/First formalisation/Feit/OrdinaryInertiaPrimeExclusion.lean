import Feit.OrdinaryPrimeReturnFamily
import Feit.OrdinaryPrimeInertiaContradiction

/-! Prime-order returns are excluded for the actual inertia homomorphism.
The finite return family and its genuine inertia lifts are constructed from
its image before invoking the proved splitting-weight contradiction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryInertiaReturnHom

open NumberField NumberFieldModularSystem SimpleRepresentationClasses
variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  (hθ : ∀ σ : inertia N θ X R P, FixesFieldInCyclotomicClosure θ.field σ.val)
  (hG : BrauerRealisationInput G)
  (hroots : ∀ σ : inertia N θ X R P, ∀ z : cyclotomicClosure,
    z ^ Nat.card (G ⧸ N) = 1 → σ.val z = z)
  {ℓ p : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})] [Fact p.Prime]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]

theorem no_order_p_return
    (hℓ : ℓ.Prime) (hpℓ : ¬ ℓ ∣ p)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (S : Sylow p H) (c : Class E N)
    (hfixed : ∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c)
    (hcoef : ¬ p ∣ ModularCoefficientHom.coefficient N (representation E N c)
      (L.splittingReduction (residueField R.field P) E))
    (σ : inertia N θ X R P)
    (hp : orderOf (hom N θ X R P hθ hG hroots σ) = p) : False := by
  let : Finite (G ⧸ N →* ℂˣ) := ExtensionReturnHom.lineGroup_finite
  exact R.no_prime_inertia_return_of_fixed_coefficient P E hℓ hpℓ hG hL L N ι S c
    hfixed hcoef (lineFamily N θ X R P hθ hG hroots σ)
    (returnSubgroup_card N θ X R P hθ hG hroots σ hp)
    (lineFamily_kills N θ X R P hθ hG hroots σ)
    (family_order_on_complement N θ X R P hθ hG hroots ι hι σ hp)
    (fun q => (familyLift N θ X R P hθ hG hroots σ q).val)
    (family_return N θ X R P hθ hG hroots σ)
    (family_inertia N θ X R P hθ hG hroots σ)

include hθ hroots

/-- In the single-prime quotient case, the actual inertia fixes the same
original ordinary extension. No return family is assumed. -/
theorem inertia_fixes_of_p_power_quotient {a : ℕ}
    (hcard : Nat.card (G ⧸ N) = p ^ a)
    (hℓ : ℓ.Prime) (hpℓ : ¬ ℓ ∣ p)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (S : Sylow p H) (c : Class E N)
    (hfixed : ∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c)
    (hcoef : ¬ p ∣ ModularCoefficientHom.coefficient N (representation E N c)
      (L.splittingReduction (residueField R.field P) E)) :
    ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val := by
  apply (hom_trivial_iff N θ X R P hθ hG hroots).mp
  by_contra hne
  obtain ⟨σ, hp⟩ := exists_order_p_return N θ X R P hθ hG hroots hcard hne
  exact no_order_p_return N θ X R P hθ hG hroots E hℓ hpℓ hL L ι hι S c
    hfixed hcoef σ hp

omit [Fact p.Prime] in
/-- For the actual two-prime quotient, the two fixed-constituent stages
exclude every nontrivial return image. The supplied constituents are actual
simple classes with literal coefficients in the same chosen X reduction. -/
theorem inertia_fixes_of_two_prime_quotient {a b : ℕ}
    (hcard : Nat.card (G ⧸ N) = 2 ^ a * 3 ^ b)
    (hℓ : ℓ.Prime) (hℓ2 : ¬ ℓ ∣ 2) (hℓ3 : ¬ ℓ ∣ 3)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (hclasses : ∀ r : ℕ, r = 2 ∨ r = 3 →
      ∃ (S : Sylow r H) (c : Class E N),
        (∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c) ∧
        ¬ r ∣ ModularCoefficientHom.coefficient N (representation E N c)
          (L.splittingReduction (residueField R.field P) E)) :
    ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val := by
  apply (hom_trivial_iff N θ X R P hθ hG hroots).mp
  by_contra hne
  obtain ⟨r, hr, σ, horder⟩ :=
    exists_two_or_three_order_return N θ X R P hθ hG hroots hcard hne
  let : Fact r.Prime := ⟨by rcases hr with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  have hℓr : ¬ ℓ ∣ r := by rcases hr with rfl | rfl; exact hℓ2; exact hℓ3
  obtain ⟨S, c, hfixed, hcoef⟩ := hclasses r hr
  exact no_order_p_return N θ X R P hθ hG hroots E hℓ hℓr hL L ι hι S c
    hfixed hcoef σ horder

end Feit.OrdinaryInertiaReturnHom

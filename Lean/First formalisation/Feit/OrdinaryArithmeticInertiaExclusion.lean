import Feit.OrdinaryInertiaPrimeExclusion
import Feit.OrdinaryInertiaReturnArithmetic
import Feit.OrdinaryInertiaUnramified

/-! The actual cyclic inertia detector with arithmetic fixedness derived.
The remaining modular inputs are genuine fixed simple classes with literal
coefficients in the same chosen ordinary extension's splitting reduction.
The final value-field ramification conclusion follows from the proved
finite-inertia criterion, not from a field conclusion supplied as input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryArithmeticInertiaExclusion

open NumberField NumberFieldModularSystem SimpleRepresentationClasses
open OrdinaryInertiaReturnHom

private theorem forall_mem_of_comap {A B : Type*} [Group A] [Group B]
    (f : A →* B) (K : Subgroup B) (q : A → Prop)
    (h : ∀ x : K.comap f, q x.val) : ∀ x, f x ∈ K → q x :=
  fun x hx => h ⟨x, hx⟩

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (ℓ : ℕ) [Fact ℓ.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (hG : BrauerRealisationInput G)
  (he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 θ.field) = 1)
  (hcop : ℓ.Coprime (Nat.card (G ⧸ N)))
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]

local notation "hθ" => OrdinaryInertiaReturnArithmetic.lower_fixed N θ X R ℓ P he
local notation "hroots" => OrdinaryInertiaReturnArithmetic.quotient_roots_fixed N θ X R ℓ P hcop

omit [IsCyclic (G ⧸ N)] [N.Normal] in
private theorem unramified_of_actual_inertia_fixed
    (hfix : ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  exact R.characterField_unramified_of_inertia_fixed ℓ P hG
    (forall_mem_of_comap R.coefficientRestriction (P.inertia (R.field ≃ₐ[ℚ] R.field))
      (fun σ => Irr.galoisConjugate hG σ X.val = X.val) hfix)

theorem no_order_p_return {p : ℕ} [Fact p.Prime]
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (S : Sylow p H) (c : Class E N)
    (hfixed : ∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c)
    (hcoef : ¬ p ∣ ModularCoefficientHom.coefficient N (representation E N c)
      (L.splittingReduction (residueField R.field P) E))
    (σ : inertia N θ X R P)
    (hp : orderOf (hom N θ X R P hθ hG hroots σ) = p) : False := by
  let : Finite (G ⧸ N →* ℂˣ) := ExtensionReturnHom.lineGroup_finite
  have hdvd : p ∣ Nat.card (G ⧸ N) := by
    rw [← hp, ← ExtensionReturnHom.lineGroup_card (E := G ⧸ N)]
    exact orderOf_dvd_natCard _
  have hℓp : ¬ ℓ ∣ p := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_right hdvd)
  exact OrdinaryInertiaReturnHom.no_order_p_return N θ X R P hθ hG hroots E
    (Fact.out : ℓ.Prime) hℓp hL L ι hι S c hfixed hcoef σ hp

include he hcop in
theorem inertia_fixes_of_two_prime_quotient {a b : ℕ}
    (hcard : Nat.card (G ⧸ N) = 2 ^ a * 3 ^ b)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (hclasses : ∀ p : ℕ, p = 2 ∨ p = 3 →
      ∃ (S : Sylow p H) (c : Class E N),
        (∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c) ∧
        ¬ p ∣ ModularCoefficientHom.coefficient N (representation E N c)
          (L.splittingReduction (residueField R.field P) E)) :
    ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val := by
  apply (hom_trivial_iff N θ X R P hθ hG hroots).mp
  by_contra hne
  obtain ⟨p, hp, σ, horder⟩ :=
    exists_two_or_three_order_return N θ X R P hθ hG hroots hcard hne
  let : Fact p.Prime := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  obtain ⟨S, c, hfixed, hcoef⟩ := hclasses p hp
  exact no_order_p_return N θ X R ℓ P hG he hcop E hL L ι hι S c hfixed hcoef σ horder

include hG he hcop in
theorem characterField_unramified_of_two_prime_quotient {a b : ℕ}
    (hcard : Nat.card (G ⧸ N) = 2 ^ a * 3 ^ b)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (hclasses : ∀ p : ℕ, p = 2 ∨ p = 3 →
      ∃ (S : Sylow p H) (c : Class E N),
        (∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c) ∧
        ¬ p ∣ ModularCoefficientHom.coefficient N (representation E N c)
          (L.splittingReduction (residueField R.field P) E)) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  exact unramified_of_actual_inertia_fixed N θ X R ℓ P hG
    (inertia_fixes_of_two_prime_quotient N θ X R ℓ P hG he hcop E hcard hL L ι hι hclasses)

end Feit.OrdinaryArithmeticInertiaExclusion

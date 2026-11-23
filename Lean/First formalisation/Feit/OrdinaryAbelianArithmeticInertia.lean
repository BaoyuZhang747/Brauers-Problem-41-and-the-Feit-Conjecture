import Feit.OrdinaryAbelianInertiaReturnHom
import Feit.OrdinaryAbelianPrimeInertiaContradiction
import Feit.OrdinaryInertiaUnramified

/-! Same-X unramifiedness for an abelian two-group quotient. All actual
inertia return data and the extension of the simple normal module are
constructed. The lower field's unramifiedness and an actual invariant normal
constituent with odd coefficient remain explicit; a basic-set adapter supplies
the latter separately. No cyclic quotient or desired field conclusion is an
input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryAbelianArithmeticInertia

open NumberField NumberFieldModularSystem
open OrdinaryInertiaReturnHom (inertia)
open OrdinaryAbelianInertiaReturnHom

private theorem forall_mem_of_comap {A B : Type*} [Group A] [Group B]
    (f : A →* B) (K : Subgroup B) (q : A → Prop)
    (h : ∀ x : K.comap f, q x.val) : ∀ x, f x ∈ K → q x :=
  fun x hx => h ⟨x, hx⟩

theorem coprime_exponent_of_two_group {A : Type*} [Group A] [Finite A]
    (hA : IsPGroup 2 A) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓtwo : ℓ ≠ 2) :
    ℓ.Coprime (Monoid.exponent A) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hA.exists_card_eq
  have hnot : ¬ ℓ ∣ 2 := fun h => hℓtwo ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h)
  have hcop : ℓ.Coprime (Nat.card A) := by
    rw [ha]
    exact (hℓ.coprime_iff_not_dvd.mpr hnot).pow_right a
  exact hcop.coprime_dvd_right Group.exponent_dvd_nat_card

variable {G W : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
  (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (ℓ : ℕ) [Fact ℓ.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (hG : BrauerRealisationInput G)
  (he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 θ.field) = 1)
  (hQ : IsPGroup 2 (G ⧸ N)) (hℓtwo : ℓ ≠ 2)
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [CharP E ℓ] [AddCommGroup W] [Module E W] [FiniteDimensional E W]

local notation "hθ" => OrdinaryInertiaReturnArithmetic.lower_fixed N θ X R ℓ P he
local notation "hlines" => OrdinaryInertiaReturnArithmetic.quotient_lines_fixed N θ X R ℓ P
  (coprime_exponent_of_two_group hQ (Fact.out : ℓ.Prime) hℓtwo)

theorem no_order_two_return
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv Φ
      (Φ.comp (conjugationAction N g).toMonoidHom)))
    (hodd : Odd (ModularCoefficientHom.coefficient N Φ
      (L.splittingReduction (residueField R.field P) E)))
    (σ : inertia N θ X R P)
    (hp : orderOf (hom N θ X R P hθ hG hlines σ) = 2) : False := by
  let : Finite (G ⧸ N →* ℂˣ) := lineGroup_finite
  have hnot : ¬ ℓ ∣ 2 := fun h => hℓtwo
    ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).mp h)
  have hchar : ringChar E ≠ 2 := by rwa [ringChar.eq E ℓ]
  exact R.no_two_inertia_return_of_odd_coefficient P E (Fact.out : ℓ.Prime) hnot
    hG hL L N Φ hinv hQ hchar hodd
    (lineFamily N θ X R P hθ hG hlines σ)
    (returnSubgroup_card N θ X R P hθ hG hlines σ hp)
    (lineFamily_kills N θ X R P hθ hG hlines σ)
    (family_order N θ X R P hθ hG hlines σ hp)
    (fun q => (familyLift N θ X R P hθ hG hlines σ q).val)
    (family_return N θ X R P hθ hG hlines σ)
    (family_inertia N θ X R P hθ hG hlines σ)

include he hQ hℓtwo in
theorem inertia_fixes_of_odd_coefficient
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv Φ
      (Φ.comp (conjugationAction N g).toMonoidHom)))
    (hodd : Odd (ModularCoefficientHom.coefficient N Φ
      (L.splittingReduction (residueField R.field P) E))) :
    ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val := by
  apply (hom_trivial_iff N θ X R P hθ hG hlines).mp
  by_contra hne
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hQ.exists_card_eq
  obtain ⟨σ, horder⟩ := exists_order_p_return N θ X R P hθ hG hlines ha hne
  exact no_order_two_return N θ X R ℓ P hG he hQ hℓtwo E hL L Φ hinv hodd σ horder

include hG he hQ hℓtwo in
theorem characterField_unramified_of_odd_coefficient
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv Φ
      (Φ.comp (conjugationAction N g).toMonoidHom)))
    (hodd : Odd (ModularCoefficientHom.coefficient N Φ
      (L.splittingReduction (residueField R.field P) E))) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  exact R.characterField_unramified_of_inertia_fixed ℓ P hG
    (forall_mem_of_comap R.coefficientRestriction (P.inertia (R.field ≃ₐ[ℚ] R.field))
      (fun σ => Irr.galoisConjugate hG σ X.val = X.val)
      (inertia_fixes_of_odd_coefficient N θ X R ℓ P hG he hQ hℓtwo E
        hL L Φ hinv hodd))

end Feit.OrdinaryAbelianArithmeticInertia

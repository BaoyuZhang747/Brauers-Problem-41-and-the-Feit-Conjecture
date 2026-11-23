import Feit.OrdinaryArithmeticInertiaExclusion
import Feit.OrdinaryBasicSetOvergroupClasses

/-! The cyclic two-prime inertia detector from genuine integral basic-set
data. Both fixed modular classes, both prime-to-p coefficients, the actual
return homomorphism, its finite prime-order return family and the original
value-field ramification conclusion are derived internally. The actual
common-field representation family and its H-equivariance remain explicit;
they are not replaced by coefficient-equivariance assumptions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryCyclicInertiaDetector

open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {A I : Type} [Group A] [Finite A] [Fintype I] [DecidableEq I]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
  [IsCyclic (A ⧸ B)] [IsCyclic (B ⧸ N.subgroupOf B)]
  (α : Irr B) (X : CharacterExtensions B α)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (ℓ : ℕ) [Fact ℓ.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [Algebra (localRing R.field P) E]
  [IsScalarTower (localRing R.field P) (residueField R.field P) E]

include hNB in
theorem characterField_unramified_of_integralBasicSet {a b : ℕ}
    (hcard : Nat.card (A ⧸ B) = 2 ^ a * 3 ^ b)
    (hA : BrauerRealisationInput A)
    (he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1)
    (hcop : ℓ.Coprime (Nat.card (A ⧸ B)))
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (H : Subgroup A) [MulAction H I]
    (hH : Function.Surjective ((QuotientGroup.mk' B).comp H.subtype))
    (m : I → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (ρ : ∀ i, Representation R.field N (m i → R.field))
    (r : CompatibleResidueRootLift (localRing R.field P) E (primeRegularExponent ℓ N)) :
    letI : CharP (residueField R.field P) ℓ :=
      characteristic_of_liesOver R.field P (Fact.out : ℓ.Prime)
    letI : CharP E ℓ :=
      charP_of_injective_algebraMap (algebraMap (residueField R.field P) E).injective ℓ
    ∀ (_htrace : StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
      (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)) r)
    (_e : ∀ g : H, ∀ i, Representation.Equiv
      (pull (MulAut.conjNormal (g : A)) (ρ i)) (ρ (g • i)))
    (T : Set (Class E N))
    (_hT : ∀ g : H, ∀ c, c ∈ T → automorphism (MulAut.conjNormal (g : A)) c ∈ T)
    (_hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => m i → R.field) ρ r (selectedClass (S := T)))
    (i : I) (_hi : ∀ g : H, g • i = i)
    (θ : OrdinaryIrreducibleCharacter N)
    (_eρ : Representation.Equiv θ.representation
      (coordinateScalarExtension R.field.subtype (ρ i)))
    (_hX : ∀ n : N, X.val n = θ.character n),
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  let : CharP (residueField R.field P) ℓ :=
    characteristic_of_liesOver R.field P (Fact.out : ℓ.Prime)
  let : CharP E ℓ :=
    charP_of_injective_algebraMap (algebraMap (residueField R.field P) E).injective ℓ
  intro htrace e T hT hbase i hi θ eρ hX
  apply OrdinaryArithmeticInertiaExclusion.characterField_unramified_of_two_prime_quotient
    B α X R ℓ P hA he hcop E hcard hL L H.subtype hH
  intro p hp
  let : Fact p.Prime := ⟨by rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three⟩
  exact R.exists_sylow_fixed_overgroup_coefficient P E (Fact.out : ℓ.Prime) hL L
    N B hNB H m ρ r htrace e T hT hbase i hi θ eρ hX p

end Feit.OrdinaryCyclicInertiaDetector

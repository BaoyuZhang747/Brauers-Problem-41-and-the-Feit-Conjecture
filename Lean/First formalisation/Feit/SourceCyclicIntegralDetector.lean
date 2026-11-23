import Feit.LiteralOrdinaryCyclicDetector
import Feit.SourceCyclicDetectorGroups
import Feit.CyclotomicPrimeLayer

/-! The literal internal semidirect-product groups in the cyclic source
detectors. Normality, both cyclic quotients, their exact cardinality and the
complement's surjective quotient map are derived from the source order data.
The stable lattice is constructed. The basic set is still expressed in one
specified coefficient diagram; identification with a separately fixed global
Brauer convention is a separate obligation, not an implicit universal premise.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceCyclicIntegralDetector

open NumberField NumberFieldModularSystem OrdinaryCharacterAction
open ResidueBrauerCharacter IntegralFunctionBasis CyclicSemidirectDetectorGeometry

variable {A : Type} [Group A] [Finite A]

theorem dyadic_coprime {a m : ℕ} (hm : Odd m) : (2 ^ a).Coprime m := by
  exact (Nat.coprime_two_left.mpr hm).pow_left a

theorem two_prime_coprime {a b m : ℕ} (hm : m.Coprime 6) :
    (2 ^ a * 3 ^ b).Coprime m := by
  have h2 : 2 ∣ 6 := by decide
  have h3 : 3 ∣ 6 := by decide
  exact Nat.coprime_mul_iff_left.mpr
    ⟨(hm.of_dvd_right h2).symm.pow_left a, (hm.of_dvd_right h3).symm.pow_left b⟩

theorem odd_prime_coprime_dyadic {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (a : ℕ) : ℓ.Coprime (2 ^ a) := by
  apply Nat.Coprime.pow_right a
  exact hℓ.coprime_iff_not_dvd.mpr
    (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h))

/-- Actual source groups, literal ordinary/Brauer functions, and the same
prescribed extension X. All subgroup and stable-lattice adapters are derived.
The two elementary coprimality inputs are discharged by the source's oddness
or (m,6)=1 hypotheses and its allowed detector prime using the lemmas above.
-/
theorem characterField_unramified
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a b m : ℕ) (ho : orderOf φ = (2 ^ a * 3 ^ b) * m)
    (hm : (2 ^ a * 3 ^ b).Coprime m)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ.Coprime (2 ^ a * 3 ^ b))
    (hA : BrauerRealisationInput A) :
    let B := overgroup N φ (2 ^ a * 3 ^ b)
    let H := complement φ m
    letI := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
    ∀ (α : Irr B) (X : CharacterExtensions B α)
      (ℬ : Set (Irr N))
      (D : CommonDetectorCoefficientField X.val (selectedCharacter (B := ℬ)))
      (P : Ideal (𝓞 D.normalFamily.field)) [P.IsMaximal]
      [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
      (E : Type) [Field E] [IsAlgClosed E]
      [Algebra (residueField D.normalFamily.field P) E]
      [Algebra (localRing D.normalFamily.field P) E]
      [IsScalarTower (localRing D.normalFamily.field P)
        (residueField D.normalFamily.field P) E]
      (_he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1)
      (_hℬ : IsStable ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) ℬ)
      (ρ : Irr N) (_hρ : ρ ∈ ℬ)
      (_hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
      (_hαρ : ∀ n : N, α ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = ρ n)
      (_hL : LatticeIndependenceInput
        (systemOfLiesOver D.normalFamily.field P (Fact.out : ℓ.Prime)))
      (r : CompatibleResidueRootLift (localRing D.normalFamily.field P) E
        (primeRegularExponent ℓ N)),
      letI : CharP (residueField D.normalFamily.field P) ℓ :=
        characteristic_of_liesOver D.normalFamily.field P (Fact.out : ℓ.Prime)
      letI : CharP E ℓ := charP_of_injective_algebraMap
        (algebraMap (residueField D.normalFamily.field P) E).injective ℓ
      ∀ (_htrace : StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
        (systemOfLiesOver D.normalFamily.field P (Fact.out : ℓ.Prime)) r)
        (S : Set (IrreducibleBrauerFunction (K := ℂ) (Fact.out : ℓ.Prime) r))
        (_hS : ∀ g : H, ∀ ψ ∈ S, (MulAut.conjNormal (g : A) : MulAut N) • ψ ∈ S)
        (_hbase : IsBasisOfLattice
          (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
            selectedCharacter i n.val)
          (fun ψ : S => ψ.val.val)),
        (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  dsimp only
  let B := overgroup N φ (2 ^ a * 3 ^ b)
  let H := complement φ m
  let := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
  let : IsCyclic H := inferInstanceAs (IsCyclic (Subgroup.zpowers (φ ^ m)))
  have hcomp : B.IsComplement' H :=
    SourceCyclicDetectorGroups.overgroup_complement N φ hsplit ho hm
  let : IsCyclic (A ⧸ B) := isCyclic_of_surjective
    (ComplementQuotientLines.quotientEquiv B H hcomp).toMonoidHom
    (ComplementQuotientLines.quotientEquiv B H hcomp).surjective
  let : IsCyclic (B ⧸ N.subgroupOf B) :=
    overgroup_quotient_cyclic N φ hsplit (2 ^ a * 3 ^ b)
  have hcard : Nat.card (A ⧸ B) = 2 ^ a * 3 ^ b :=
    SourceCyclicDetectorGroups.quotient_card N φ hsplit ho hm
  have hcop : ℓ.Coprime (Nat.card (A ⧸ B)) := hcard ▸ hℓ
  intro α X ℬ D P hP hPo E hE hEc hEk hEO hEt he hℬ ρ hρ hinv hαρ hL r
  exact LiteralOrdinaryCyclicDetector.characterField_unramified_of_source_functions
    N B le_sup_left α X H ℬ D ℓ P E hcard hA he hcop
    (ComplementQuotientLines.quotient_on_complement_surjective B H hcomp)
    hℬ ρ hρ hinv hαρ hL
    (stableIntegralLattice (localRing D.normalFamily.field P) D.ambientRepresentation) r

end Feit.SourceCyclicIntegralDetector

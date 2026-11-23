import Feit.OrdinaryAbelianArithmeticInertia
import Feit.OrdinaryBasicSetFixedClass
import Feit.CyclicOvergroupFixedClass
import Feit.ComplementFixedOddExtension

/-! Integral basic sets imply unramifiedness for the same chosen ordinary
extension across an abelian two-group quotient. The first fixed modular
class, its odd coefficient, the fixed class above it in the cyclic middle
overgroup, its invariance under the entire ambient group, its extension, and
the actual inertia exclusion are all derived. The lower ordinary value field
is assumed unramified; the source's rational middle character supplies this.
This assembles the representation and arithmetic argument of
`abelian_two_detector.tex`, lines 35--130, without cyclicity of A/B. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryAbelianBasicSetUnramified

open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {A H I : Type} [Group A] [Finite A] [Group H] [Finite H]
  [Fintype I] [DecidableEq I] [MulAction H I]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
  [IsCyclic (B ⧸ N.subgroupOf B)] [IsMulCommutative (A ⧸ B)]
  (α : Irr B) (X : CharacterExtensions B α)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (ℓ : ℕ) [Fact ℓ.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [Algebra (localRing R.field P) E]
  [IsScalarTower (localRing R.field P) (residueField R.field P) E]
  [CharP (residueField R.field P) ℓ] [CharP E ℓ]

include hNB in
theorem characterField_unramified
    (hA : BrauerRealisationInput A)
    (he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1)
    (hQ : IsPGroup 2 (A ⧸ B)) (hℓtwo : ℓ ≠ 2)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* A) (hH : IsPGroup 2 H)
    (hsurj : Function.Surjective ((QuotientGroup.mk' B).comp ι))
    (m : I → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (ρ : ∀ i, Representation R.field N (m i → R.field))
    (r : CompatibleResidueRootLift (localRing R.field P) E (primeRegularExponent ℓ N))
    (htrace : StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
      (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)) r)
    (e : ∀ g : H, ∀ i, Representation.Equiv
      (pull (MulAut.conjNormal (ι g)) (ρ i)) (ρ (g • i)))
    (T : Set (Class E N))
    (hT : ∀ g : H, ∀ c, c ∈ T → automorphism (MulAut.conjNormal (ι g)) c ∈ T)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => m i → R.field) ρ r (selectedClass (S := T)))
    (i : I) (hi : ∀ g : H, g • i = i)
    (θ : OrdinaryIrreducibleCharacter N)
    (eρ : Representation.Equiv θ.representation
      (coordinateScalarExtension R.field.subtype (ρ i)))
    (hX : ∀ a : N, X.val a = θ.character a) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, _, hfixed, hcoef⟩ := OrdinaryBasicSetFixedClass.exists_fixed_restriction
    N m ρ ι hH (Fact.out : ℓ.Prime) (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)) hL
    r htrace e T hT hbase i hi R.field.subtype θ X.val.realization R.representation
    eρ R.affords (by simpa only [Irr.realization_character] using hX) L
  obtain ⟨d, _, hdfixed, hdcoef⟩ := exists_fixed_above_ambient_restriction
    N B hNB ι hH (L.splittingReduction (residueField R.field P) E) c hfixed hcoef
  have hinv := invariant_of_quotient_surjective_fixed B d ι hsurj hdfixed
  have hodd : Odd (ModularCoefficientHom.coefficient B (representation E B d)
      (L.splittingReduction (residueField R.field P) E)) :=
    Nat.not_even_iff_odd.mp (fun heven => hdcoef (even_iff_two_dvd.mp heven))
  exact OrdinaryAbelianArithmeticInertia.characterField_unramified_of_odd_coefficient
    B α X R ℓ P hA he hQ hℓtwo E hL L (representation E B d) hinv hodd

include hNB in
/-- The source's rational middle character removes the lower-field
ramification hypothesis altogether. -/
theorem characterField_unramified_of_rational
    (hA : BrauerRealisationInput A) (hrational : α.field = ⊥)
    (hQ : IsPGroup 2 (A ⧸ B)) (hℓtwo : ℓ ≠ 2)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (ι : H →* A) (hH : IsPGroup 2 H)
    (hsurj : Function.Surjective ((QuotientGroup.mk' B).comp ι))
    (m : I → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (ρ : ∀ i, Representation R.field N (m i → R.field))
    (r : CompatibleResidueRootLift (localRing R.field P) E (primeRegularExponent ℓ N))
    (htrace : StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
      (systemOfLiesOver R.field P (Fact.out : ℓ.Prime)) r)
    (e : ∀ g : H, ∀ i, Representation.Equiv
      (pull (MulAut.conjNormal (ι g)) (ρ i)) (ρ (g • i)))
    (T : Set (Class E N))
    (hT : ∀ g : H, ∀ c, c ∈ T → automorphism (MulAut.conjNormal (ι g)) c ∈ T)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => m i → R.field) ρ r (selectedClass (S := T)))
    (i : I) (hi : ∀ g : H, g • i = i)
    (θ : OrdinaryIrreducibleCharacter N)
    (eρ : Representation.Equiv θ.representation
      (coordinateScalarExtension R.field.subtype (ρ i)))
    (hX : ∀ a : N, X.val a = θ.character a) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  have he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1 :=
    CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic 1 ℓ
      (Fact.out : ℓ.Prime).not_dvd_one α.field (by rw [hrational]; exact bot_le)
  exact characterField_unramified N B hNB α X R ℓ P E hA he hQ hℓtwo hL L ι hH
    hsurj m ρ r htrace e T hT hbase i hi θ eρ hX

end Feit.OrdinaryAbelianBasicSetUnramified

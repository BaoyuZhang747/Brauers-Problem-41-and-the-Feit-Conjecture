import Feit.OrdinaryBasicSetFixedClass
import Feit.CyclicOvergroupFixedClass
import Feit.OrdinaryPrimeInertiaContradiction

/-! The actual single-prime detector contradiction, starting with the
integral basic set and the prescribed same ordinary extension. Both fixed
modular classes and both nondivisible coefficients are constructed internally.
The two cyclic quotients are the actual A/B and B/N. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {A I Q : Type} [Group A] [Finite A] [Fintype I] [DecidableEq I]
  [Group Q] [Finite Q] {X : Irr A}
  (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ p : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})] [Fact p.Prime]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [Algebra (localRing R.field P) E]
  [IsScalarTower (localRing R.field P) (residueField R.field P) E]
  [CharP (residueField R.field P) ℓ] [CharP E ℓ]

/-- No actual order-p inertia return family exists when the prescribed
ordinary restriction is the fixed member of the given integral basic set.
The p-group used in both fixed-class arguments is a Sylow subgroup of H. -/
theorem no_prime_inertia_return_of_basicSet
    (hℓ : ℓ.Prime) (hpℓ : ¬ ℓ ∣ p) (hA : BrauerRealisationInput A)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
    [IsCyclic (A ⧸ B)] [IsCyclic (B ⧸ N.subgroupOf B)]
    (H : Subgroup A) (S : Sylow p H) [MulAction S I]
    (m : I → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (ρ : ∀ i, Representation R.field N (m i → R.field))
    (r : CompatibleResidueRootLift (localRing R.field P) E (primeRegularExponent ℓ N))
    (htrace : StableReductionBrauerTraceInput hℓ (systemOfLiesOver R.field P hℓ) r)
    (e : ∀ g : S, ∀ i, Representation.Equiv
      (pull (MulAut.conjNormal ((g : H) : A)) (ρ i)) (ρ (g • i)))
    (T : Set (Class E N))
    (hT : ∀ g : S, ∀ c, c ∈ T →
      automorphism (MulAut.conjNormal ((g : H) : A)) c ∈ T)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => m i → R.field) ρ r (selectedClass (S := T)))
    (i : I) (hi : ∀ g : S, g • i = i)
    (θ : OrdinaryIrreducibleCharacter N)
    (eρ : Representation.Equiv θ.representation
      (coordinateScalarExtension R.field.subtype (ρ i)))
    (hX : ∀ a : N, X a = θ.character a)
    (ν : Q →* (A →* ℂˣ)) (hcard : Nat.card Q = p)
    (hKill : ∀ (a : Q) (b : B), ν a b = 1)
    (horder : ∃ a : Q, orderOf ((ν a).comp H.subtype) = p)
    (σ : Q → (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hreturn : ∀ a, Irr.galoisConjugate hA (σ a) X = X.twist (ν a))
    (hinertia : ∀ a,
      R.coefficientRestriction (σ a) ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) : False := by
  let ι : S →* A := H.subtype.comp (S : Subgroup H).subtype
  obtain ⟨c, _, hfixed, hcoef⟩ := OrdinaryBasicSetFixedClass.exists_fixed_restriction
    N m ρ ι S.isPGroup' hℓ (systemOfLiesOver R.field P hℓ) hL
    r htrace e T hT hbase i hi R.field.subtype θ X.realization R.representation
    eρ R.affords (by simpa only [Irr.realization_character] using hX) L
  obtain ⟨d, _, hdfixed, hdcoef⟩ := exists_fixed_above_complement_sylow
    N B hNB H S (L.splittingReduction (residueField R.field P) E) c hfixed hcoef
  exact R.no_prime_inertia_return_of_fixed_coefficient P E hℓ hpℓ hA hL L
    B H.subtype S d hdfixed hdcoef ν hcard hKill horder σ hreturn hinertia

end Feit.FiniteCyclotomicRealisation

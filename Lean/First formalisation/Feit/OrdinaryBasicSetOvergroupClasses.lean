import Feit.OrdinaryBasicSetInertiaContradiction

/-! Actual basic-set data with the full complement action constructs the
Sylow-fixed overgroup class for every prime. There is no coefficient or
fixed-class premise and no inertia-return family in this interface. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {A I : Type} [Group A] [Finite A] [Fintype I] [DecidableEq I]
  {X : Irr A} (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [Algebra (localRing R.field P) E]
  [IsScalarTower (localRing R.field P) (residueField R.field P) E]
  [CharP (residueField R.field P) ℓ] [CharP E ℓ]

/-- The class needed for the inertia detector is constructed for every
prime by restricting the given full H-action to an actual Sylow subgroup.
Only B/N needs to be cyclic in this class-construction step. -/
theorem exists_sylow_fixed_overgroup_coefficient
    (hℓ : ℓ.Prime)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
    [IsCyclic (B ⧸ N.subgroupOf B)]
    (H : Subgroup A) [MulAction H I]
    (m : I → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (ρ : ∀ i, Representation R.field N (m i → R.field))
    (r : CompatibleResidueRootLift (localRing R.field P) E (primeRegularExponent ℓ N))
    (htrace : StableReductionBrauerTraceInput hℓ (systemOfLiesOver R.field P hℓ) r)
    (e : ∀ g : H, ∀ i, Representation.Equiv
      (pull (MulAut.conjNormal (g : A)) (ρ i)) (ρ (g • i)))
    (T : Set (Class E N))
    (hT : ∀ g : H, ∀ c, c ∈ T → automorphism (MulAut.conjNormal (g : A)) c ∈ T)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => m i → R.field) ρ r (selectedClass (S := T)))
    (i : I) (hi : ∀ g : H, g • i = i)
    (θ : OrdinaryIrreducibleCharacter N)
    (eρ : Representation.Equiv θ.representation
      (coordinateScalarExtension R.field.subtype (ρ i)))
    (hX : ∀ a : N, X a = θ.character a)
    (p : ℕ) [Fact p.Prime] :
    ∃ S : Sylow p H, ∃ c : Class E B,
      (∀ g : S, automorphism (MulAut.conjNormal ((g : H) : A)) c = c) ∧
      ¬ p ∣ ModularCoefficientHom.coefficient B (SimpleRepresentationClasses.representation E B c)
        (L.splittingReduction (residueField R.field P) E) := by
  classical
  let S : Sylow p H := Classical.choice inferInstance
  let : MulAction S I := MulAction.compHom I (S : Subgroup H).subtype
  let ι : S →* A := H.subtype.comp (S : Subgroup H).subtype
  obtain ⟨c, _, hfixed, hcoef⟩ := OrdinaryBasicSetFixedClass.exists_fixed_restriction
    N m ρ ι S.isPGroup' hℓ (systemOfLiesOver R.field P hℓ) hL
    r htrace (fun g i => e (g : H) i) T (fun g => hT (g : H)) hbase i
    (fun g => hi (g : H)) R.field.subtype θ X.realization R.representation
    eρ R.affords (by simpa only [Irr.realization_character] using hX) L
  obtain ⟨d, _, hdfixed, hdcoef⟩ := exists_fixed_above_complement_sylow
    N B hNB H S (L.splittingReduction (residueField R.field P) E) c hfixed hcoef
  exact ⟨S, d, hdfixed, hdcoef⟩

end Feit.FiniteCyclotomicRealisation

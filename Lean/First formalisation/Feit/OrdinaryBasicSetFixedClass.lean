import Feit.BasicSetFixedCoefficient
import Feit.OrdinaryRestrictionDecomposition

/-! The first fixed modular class lies in the literal restriction of the
chosen ordinary extension's reduced lattice. Its nondivisible coefficient
comes from an actual integral basic set, followed by proved compatibility
of ordinary restriction and lattice reduction. -/

noncomputable section
namespace Feit.OrdinaryBasicSetFixedClass

open SimpleRepresentationClasses

variable {O F k E A I P n : Type} [CommRing O] [IsDomain O]
  [Field F] [CharZero F] [Field k] [Field E] [IsAlgClosed E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]
  [Group A] [Finite A] [Fintype I] [DecidableEq I] [Group P] [MulAction P I]
  [Fintype n] [DecidableEq n]
  (N : Subgroup A) [N.Normal]
  (m : I → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (ρ : ∀ i, Representation F N (m i → F)) (ι : P →* A)

/-- All coefficient, restriction, and lattice comparisons are derived. The
remaining action compatibility is an actual fraction-field equivalence of
the given family, not equivariance of a decomposition matrix. -/
theorem exists_fixed_restriction {p ℓ : ℕ} [Fact p.Prime]
    [CharP k ℓ] [CharP E ℓ] (hP : IsPGroup p P) (hℓ : ℓ.Prime)
    (system : DVRModularSystem O F k) (hlattice : LatticeIndependenceInput system)
    (r : CompatibleResidueRootLift O E (primeRegularExponent ℓ N))
    (htrace : StableReductionBrauerTraceInput hℓ system r)
    (e : ∀ g i, Representation.Equiv
      (pull (MulAut.conjNormal (ι g)) (ρ i)) (ρ (g • i)))
    (S : Set (Class E N))
    (hS : ∀ g c, c ∈ S → automorphism (MulAut.conjNormal (ι g)) c ∈ S)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => m i → F) ρ r (selectedClass (S := S)))
    (i : I) (hi : ∀ g : P, g • i = i)
    (φ : F →+* ℂ) (θ : OrdinaryIrreducibleCharacter N)
    (X : OrdinaryIrreducibleCharacter A) (σ : Representation F A (n → F))
    (eρ : Representation.Equiv θ.representation (coordinateScalarExtension φ (ρ i)))
    (hσ : ∀ g, φ (σ.character g) = X.character g)
    (hX : ∀ a : N, X.character a = θ.character a)
    (L : StableIntegralLattice O σ) :
    ∃ c : Class E N, c ∈ S ∧
      (∀ g : P, automorphism (MulAut.conjNormal (ι g)) c = c) ∧
      ¬ p ∣ compositionWeight ((L.splittingReduction k E).comp N.subtype) c := by
  obtain ⟨c, hc, hfix, hn⟩ := BasicSetFixedCoefficient.exists_fixed_coefficient
    (fun i => m i → F) ρ ((MulAut.conjNormal : A →* MulAut N).comp ι)
    hP hℓ system hlattice r htrace e S hS hbase i hi
  refine ⟨c, hc, hfix, ?_⟩
  rwa [decompositionWeightAfterExtension_eq_restriction_of_ordinary_restriction
    system hlattice φ θ X (ρ i) σ eρ hσ N.subtype hX L c] at hn

end Feit.OrdinaryBasicSetFixedClass

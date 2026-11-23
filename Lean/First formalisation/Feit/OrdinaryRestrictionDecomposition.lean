import Feit.SplittingLatticeAutomorphism
import Feit.CoefficientCharacterEquivalence
import Feit.BrauerRealisation

/-! Actual ordinary restriction equality identifies the basic-set decomposition
coefficient with the coefficient in the restriction of a chosen reduced lattice.
The equivalence over the coefficient field is derived from complex character
equality. The only independence premise is the reviewed Serre lattice input. -/

noncomputable section
namespace Feit

open SimpleRepresentationClasses

section Equivalence

universe u
variable {O F k E G H V W : Type u} [CommRing O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Group G] [Group H]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  {ρ : Representation F H V} {σ : Representation F G W}

@[simp] theorem StableIntegralLattice.splittingReduction_comp
    (L : StableIntegralLattice O σ) (j : H →* G) :
    (L.comp j).splittingReduction k E = (L.splittingReduction k E).comp j := rfl

theorem decompositionWeightAfterExtension_eq_restriction_of_equiv
    [IsDomain O] [Finite H] [FiniteDimensional F V] [FiniteDimensional F W]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (j : H →* G) (L : StableIntegralLattice O σ)
    (e : Representation.Equiv ρ (σ.comp j)) (c : Class E H) :
    decompositionWeightAfterExtension O k E ρ c =
      compositionWeight ((L.splittingReduction k E).comp j) c :=
  StableIntegralLattice.splittingReductionMultiplicity_eq_of_equiv system h
    (stableIntegralLattice O ρ) (L.comp j) e (Carrier E H c)

end Equivalence

section Coordinates

variable {O F k E G H m n : Type} [CommRing O] [IsDomain O]
  [Field F] [Field k] [Field E] [Algebra O F] [Algebra O k] [Algebra k E]
  [Group G] [Group H] [Finite H]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Complex character equality constructs the fraction-field intertwiner;
the supplied lattice belongs to the actual ambient representation. -/
theorem decompositionWeightAfterExtension_eq_restriction_of_complex_character_eq
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (φ : F →+* ℂ) (ρ : Representation F H (m → F))
    (σ : Representation F G (n → F))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (j : H →* G) (L : StableIntegralLattice O σ)
    (hchar : (coordinateScalarExtension φ ρ).character =
      fun a => (coordinateScalarExtension φ σ).character (j a)) (c : Class E H) :
    decompositionWeightAfterExtension O k E ρ c =
      compositionWeight ((L.splittingReduction k E).comp j) c := by
  obtain ⟨e⟩ := coefficientEquiv_of_complex_character_eq φ ρ (σ.comp j) hchar
  exact decompositionWeightAfterExtension_eq_restriction_of_equiv system h j L e c

/-- The source-shaped restriction hypothesis on actual ordinary characters
supplies the character equality and irreducibility used above. -/
theorem decompositionWeightAfterExtension_eq_restriction_of_ordinary_restriction
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (φ : F →+* ℂ) (θ : OrdinaryIrreducibleCharacter H)
    (X : OrdinaryIrreducibleCharacter G)
    (ρ : Representation F H (m → F)) (σ : Representation F G (n → F))
    (eρ : Representation.Equiv θ.representation (coordinateScalarExtension φ ρ))
    (hσ : ∀ g, φ (σ.character g) = X.character g)
    (j : H →* G) (hX : ∀ a, X.character (j a) = θ.character a)
    (L : StableIntegralLattice O σ) (c : Class E H) :
    decompositionWeightAfterExtension O k E ρ c =
      compositionWeight ((L.splittingReduction k E).comp j) c := by
  let : Representation.IsIrreducible θ.representation := θ.irreducible
  let : Representation.IsIrreducible (coordinateScalarExtension φ ρ) := by
    apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    let e := LinearEquiv.ofBijective
      (Representation.IntertwiningMap.equivLinearMapAsModule θ.representation
        (coordinateScalarExtension φ ρ) eρ.toIntertwiningMap) eρ.bijective
    exact IsSimpleModule.congr e.symm
  apply decompositionWeightAfterExtension_eq_restriction_of_complex_character_eq
    system h φ ρ σ j L _ c
  funext a
  rw [← Representation.char_iso eρ, coordinateScalarExtension_character]
  exact (hX a).symm.trans (hσ (j a)).symm

end Coordinates
end Feit

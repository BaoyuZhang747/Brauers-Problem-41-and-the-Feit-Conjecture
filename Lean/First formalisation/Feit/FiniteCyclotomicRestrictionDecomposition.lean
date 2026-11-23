import Feit.OrdinaryRestrictionDecomposition
import Feit.FiniteCyclotomicFamilyEnlargement

/-! The common finite cyclotomic family and an enlarged realization of the
same ordinary extension instantiate restriction compatibility. The only
character premise is literal restriction equality. -/

noncomputable section
namespace Feit.FiniteCyclotomicFamily

open SimpleRepresentationClasses

variable {G H I O k E : Type} [Group G] [Finite G] [Group H] [Finite H]
  [Fintype I] [CommRing O] [IsDomain O] [Field k] [Field E]
  [Algebra O k] [Algebra k E]
  {χ : I → Irr H} (R : FiniteCyclotomicFamily χ)
  [Algebra O R.field]

/-- Compare the chosen normal-character coefficient with the restriction of
any stable lattice in the enlarged realization of the prescribed same X. -/
theorem decompositionWeight_eq_restriction
    (system : DVRModularSystem O R.field k) (h : LatticeIndependenceInput system)
    (X : Irr G) (S : FiniteCyclotomicRealisation X.realization)
    (hd : S.index ∣ R.index) (i : I) (j : H →* G)
    (hX : ∀ a, X (j a) = χ i a)
    (L : StableIntegralLattice O (S.enlarge R.index R.index_pos hd).representation)
    (c : Class E H) :
    decompositionWeightAfterExtension O k E (R.representation i) c =
      compositionWeight ((L.splittingReduction k E).comp j) c := by
  apply decompositionWeightAfterExtension_eq_restriction_of_ordinary_restriction
    system h R.field.subtype (χ i).realization X.realization
    (R.representation i) (S.enlarge R.index R.index_pos hd).representation
    (R.equivalence i) _ j _ L c
  · exact (S.enlarge R.index R.index_pos hd).affords
  · intro a
    simpa only [Irr.realization_character] using hX a

end Feit.FiniteCyclotomicFamily

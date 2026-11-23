import Feit.E6SplitGraphFieldRangeR43
import Feit.MatchedTensorNormal
import Feit.CharacterTypes

/-! Transport the SAME S restriction along the literal inl embedding into
the original graph-field semidirect product. Existing subgroup and character
equivalences are reused; no replacement representation or irreducibility
premise on the embedded restriction is introduced. -/
noncomputable section
namespace Feit.E6LiteralNormalRestrictionR44

variable {G T : Type*} [Group G] [Group T] (a : T →* MulAut G)
  [Finite (G ⋊[a] T)] (S : Subgroup G)

abbrev embedded : Subgroup (G ⋊[a] T) := S.map SemidirectProduct.inl

def normalEquiv : S ≃* embedded a S :=
  S.equivMapOfInjective SemidirectProduct.inl SemidirectProduct.inl_injective

theorem normalEquiv_value (x : S) :
    (normalEquiv a S x : G ⋊[a] T) = SemidirectProduct.inl (x : G) := rfl

def normalCharacter (rho : OrdinaryIrreducibleCharacter S) :
    OrdinaryIrreducibleCharacter (embedded a S) :=
  rho.pullbackOfEquiv (normalEquiv a S).symm

theorem normalCharacter_value (rho : OrdinaryIrreducibleCharacter S)
    (x : embedded a S) :
    (normalCharacter a S rho).character x = rho.character ((normalEquiv a S).symm x) := rfl

/-- Irreducibility for the literal Irr realization used by central inflation. -/
theorem upper_restriction_irreducible (X : Irr (G ⋊[a] T))
    (rho : OrdinaryIrreducibleCharacter S)
    (hX : ∀ x : S, X (SemidirectProduct.inl (x : G)) = rho.character x) :
    Representation.IsIrreducible (X.realization.representation.comp (embedded a S).subtype) := by
  let R := normalCharacter a S rho
  letI := R.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq R.representation
    (X.realization.representation.comp (embedded a S).subtype)
  funext x
  change R.character x = X.realization.character (x : G ⋊[a] T)
  rw [Irr.realization_character]
  obtain ⟨s, rfl⟩ := (normalEquiv a S).surjective x
  change rho.character ((normalEquiv a S).symm (normalEquiv a S s)) =
    X (SemidirectProduct.inl (s : G))
  rw [(normalEquiv a S).symm_apply_apply]
  exact (hX s).symm

theorem upper_restriction_character (X : Irr (G ⋊[a] T))
    (rho : OrdinaryIrreducibleCharacter S)
    (hX : ∀ x : S, X (SemidirectProduct.inl (x : G)) = rho.character x) :
    (X : (G ⋊[a] T) → ℂ) ∘ (embedded a S).subtype = (normalCharacter a S rho).character := by
  funext x
  obtain ⟨s, rfl⟩ := (normalEquiv a S).surjective x
  change X (SemidirectProduct.inl (s : G)) =
    rho.character ((normalEquiv a S).symm (normalEquiv a S s))
  rw [(normalEquiv a S).symm_apply_apply]
  exact hX s

end Feit.E6LiteralNormalRestrictionR44

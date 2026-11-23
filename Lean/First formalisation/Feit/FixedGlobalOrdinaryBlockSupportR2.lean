import Feit.ModularBlockReductionSupportR2
import Feit.FixedGlobalPublishedReductionInputsR2
import Feit.CoefficientCharacterEquivalence
import Feit.MatchedTensorNormal
import Feit.VirtualFiberProductTransport
import Feit.BrauerRealisation

/-! Ordinary reduction support in a genuine modular block, over one fixed
global residue convention and one specified finite coefficient field.
The predicate uses actual coefficient representations and actual JH counts.
Its independence of coordinate realization and stable lattice is proved from
the existing Serre input. Independence across coefficient fields, uniqueness
of the ordinary block and ordinary block-theory identification remain separate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.GlobalBrauerResidueConvention
open NumberField NumberFieldModularSystem FixedGlobalResidueLocalSystem
open ModularBlocks SimpleRepresentationClasses

variable {ℓ : ℕ} [Fact ℓ.Prime] (C : GlobalBrauerResidueConvention ℓ)
  (F : IntermediateField ℚ ℂ) [NumberField F]
  {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

/-- Actual support of a coefficient model in the modular block, using the
prime and residue embedding contracted from this one global convention. -/
def ModelSupported {d : ℕ} (b : Block C.field G)
    (ρ : Representation F G (Fin d → F)) : Prop :=
  letI := residueAlgebra F C.reduction
  CoefficientSupported (localRing F (prime F C.reduction))
    (residueField F (prime F C.reduction)) C.field b ρ

variable (hSerre : C.SerreLatticeIndependenceInput)

include hSerre in
theorem modelSupported_equiv_iff {d e : ℕ} (b : Block C.field G)
    {ρ : Representation F G (Fin d → F)} {τ : Representation F G (Fin e → F)}
    (f : Representation.Equiv ρ τ) : ModelSupported C F b ρ ↔ ModelSupported C F b τ := by
  let := prime_liesOver F C.reduction ℓ
  let := residueAlgebra F C.reduction
  exact coefficientSupported_equiv_iff
    (systemOfLiesOver F (prime F C.reduction) (Fact.out : ℓ.Prime)) (hSerre F) b f

include hSerre in
theorem modelSupported_pullGroup_iff {d : ℕ} (e : G ≃* H) (b : Block C.field G)
    (ρ : Representation F G (Fin d → F)) :
    ModelSupported C F (blockGroupEquiv e b) (pullGroup e ρ) ↔ ModelSupported C F b ρ := by
  let := prime_liesOver F C.reduction ℓ
  let := residueAlgebra F C.reduction
  exact coefficientSupported_pullGroup_iff
    (systemOfLiesOver F (prime F C.reduction) (Fact.out : ℓ.Prime)) (hSerre F) e b ρ

private theorem coefficientEquiv_ordinary {K : Type} [Field K]
    (φ : K →+* ℂ) {d e : ℕ} (χ : Irr G)
    (ρ : Representation K G (Fin d → K)) (τ : Representation K G (Fin e → K))
    (hρ : ∀ g, φ (ρ.character g) = χ g)
    (hτ : ∀ g, φ (τ.character g) = χ g) :
    Nonempty (Representation.Equiv ρ τ) := by
  have hρC : (coordinateScalarExtension φ ρ).character = (χ : G → ℂ) := by
    funext g
    rw [coordinateScalarExtension_character]
    exact hρ g
  have hτC : (coordinateScalarExtension φ τ).character = (χ : G → ℂ) := by
    funext g
    rw [coordinateScalarExtension_character]
    exact hτ g
  let : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : Representation.IsIrreducible (coordinateScalarExtension φ ρ) := by
    apply MatchedTensorNormal.isIrreducible_of_character_eq χ.realization.representation
      (coordinateScalarExtension φ ρ)
    exact χ.realization_character.trans hρC.symm
  exact coefficientEquiv_of_complex_character_eq φ ρ τ (hρC.trans hτC.symm)

include hSerre in
/-- The character determines support among actual models over this same
coefficient field. Absolute irreducibility is derived from the ordinary trace. -/
theorem modelSupported_iff_of_ordinary_character {d e : ℕ}
    (b : Block C.field G) (χ : Irr G)
    (ρ : Representation F G (Fin d → F)) (τ : Representation F G (Fin e → F))
    (hρ : ∀ g, (ρ.character g : ℂ) = χ g)
    (hτ : ∀ g, (τ.character g : ℂ) = χ g) :
    ModelSupported C F b ρ ↔ ModelSupported C F b τ := by
  obtain ⟨f⟩ := coefficientEquiv_ordinary F.subtype χ ρ τ hρ hτ
  exact modelSupported_equiv_iff C F hSerre b f

/-- A transparent ordinary support predicate at the specified coefficient
field: an actual model has every nonzero JH constituent in the actual block. -/
def OrdinarySupportedAt (b : Block C.field G) (χ : Irr G) : Prop :=
  ∃ d : ℕ, ∃ ρ : Representation F G (Fin d → F),
    (∀ g, (ρ.character g : ℂ) = χ g) ∧ ModelSupported C F b ρ

include hSerre in
/-- Any actual same-field realization tests this predicate. -/
theorem ordinarySupportedAt_iff_model {d : ℕ} (b : Block C.field G) (χ : Irr G)
    (ρ : Representation F G (Fin d → F)) (hρ : ∀ g, (ρ.character g : ℂ) = χ g) :
    OrdinarySupportedAt C F b χ ↔ ModelSupported C F b ρ := by
  constructor
  · rintro ⟨e, τ, hτ, ht⟩
    exact (modelSupported_iff_of_ordinary_character C F hSerre b χ τ ρ hτ hρ).mp ht
  · intro hr
    exact ⟨d, ρ, hρ, hr⟩

include hSerre in
theorem ordinarySupportedAt_groupEquiv_iff (e : G ≃* H) (b : Block C.field G) (χ : Irr G) :
    OrdinarySupportedAt C F (blockGroupEquiv e b) (VirtualFiberProduct.pullbackIrr e.symm χ) ↔
      OrdinarySupportedAt C F b χ := by
  constructor
  · rintro ⟨d, τ, hτ, ht⟩
    refine ⟨d, pullGroup e.symm τ, ?_, ?_⟩
    · intro g
      change (τ.character (e g) : ℂ) = χ g
      rw [hτ, VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]
    · have h := (modelSupported_pullGroup_iff C F hSerre e.symm (blockGroupEquiv e b) τ).mpr ht
      change ModelSupported C F ((blockGroupEquiv e).symm (blockGroupEquiv e b))
        (pullGroup e.symm τ) at h
      simpa only [Equiv.symm_apply_apply] using h
  · rintro ⟨d, ρ, hρ, hr⟩
    refine ⟨d, pullGroup e ρ, ?_, ?_⟩
    · intro h
      change (ρ.character (e.symm h) : ℂ) = _
      rw [hρ, VirtualFiberProduct.pullbackIrr_apply]
    · exact (modelSupported_pullGroup_iff C F hSerre e b ρ).mpr hr

end Feit.GlobalBrauerResidueConvention

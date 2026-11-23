import Feit.CliffordMatrixRecovery
import Feit.CyclotomicGaloisIrreducibility
import Feit.CharacterTypes
import Feit.MatchedTensorNormal

/-!
# Recovering a prescribed character from the explicit splitting-field input

BrauerRealisationInput chooses actual cyclotomic-closure matrices for the
prescribed ordinary character. The actual normal Hom space then constructs
the inverse-factor parameter. Its mapped matrices are projectively
irreducible and its matrix tensor affords exactly that prescribed character.
The published splitting-field input remains explicit throughout.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Feit

namespace BrauerRealisationInput
variable {G E : Type*} [Group G] [Finite G] [AddCommGroup E] [Module ℂ E]
  {N : Subgroup G} {ρ : Representation ℂ N E}

omit [Finite G] in
/-- The chosen actual realization preserves the nonzero normal intertwiner
by postcomposition with its representation equivalence. -/
theorem realise_nonzero_normalHom (h : BrauerRealisationInput G)
    (χ : OrdinaryIrreducibleCharacter G)
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (χ.representation.comp N.subtype), f ≠ 0) :
    ∃ f : Representation.IntertwiningMap ρ
      ((coordinateScalarExtension cyclotomicClosure.subtype
        (h.realise χ).representation).comp N.subtype), f ≠ 0 := by
  obtain ⟨f, hf⟩ := hAbove
  let e := CliffordHom.multiplicityEquivOfEquiv (ρ := ρ) (h.realise χ).equivalence
  refine ⟨e f, ?_⟩
  intro hz
  apply hf
  apply e.injective
  simpa only [map_zero] using hz

end BrauerRealisationInput

namespace CliffordHom.Extension
open ProjectiveCochains MatchedTensorFixedness

variable {G m : Type*} [Group G] [Finite G] [Fintype m] [DecidableEq m]
  {N : Subgroup G} [N.Normal]
  {ρ : Representation cyclotomicClosure N (m → cyclotomicClosure)}
  (P : CliffordHom.Extension N ρ) (h : BrauerRealisationInput G)
  (χ : OrdinaryIrreducibleCharacter G)

/-- The actual normal Hom dimension of the chosen realization. -/
abbrev prescribedDimension : ℕ :=
  multiplicityDimension (ρ := ρ) (h.realise χ).representation

/-- Actual inverse-factor matrices for the prescribed character, with no
coefficient representation or parameter supplied separately. -/
def prescribedMatrices : G ⧸ N →
    (Matrix (Fin (prescribedDimension (ρ := ρ) h χ))
      (Fin (prescribedDimension (ρ := ρ) h χ)) cyclotomicClosure)ˣ :=
  P.coordinateMatrices (h.realise χ).representation

omit [Finite G] [DecidableEq m] in
theorem prescribedMatrices_hasMatrixFactor :
    HasMatrixFactor (fun q r => (P.factor q r)⁻¹)
      (fun q => (P.prescribedMatrices h χ q :
        Matrix (Fin (prescribedDimension (ρ := ρ) h χ))
          (Fin (prescribedDimension (ρ := ρ) h χ)) cyclotomicClosure)) :=
  P.coordinateMatrices_hasMatrixFactor (h.realise χ).representation

/-- The literal matrix tensor associated to the constructed parameter. -/
def prescribedTensorRepresentation
    (A : G → (Matrix m m cyclotomicClosure)ˣ)
    (hA : HasMatrixFactor
      (fun g k => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N k))
      (fun g => (A g : Matrix m m cyclotomicClosure))) :
    Representation ℂ G ((m × Fin (prescribedDimension (ρ := ρ) h χ)) → ℂ) :=
  mappedTensorRepresentation cyclotomicClosure.subtype
    (fun g k => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N k)) A
    (fun g => P.prescribedMatrices h χ (QuotientGroup.mk' N g)) hA
    (fun g k => by
      simpa only [map_mul] using
        P.prescribedMatrices_hasMatrixFactor h χ (QuotientGroup.mk' N g) (QuotientGroup.mk' N k))

variable [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype ρ)]

/-- Mapped projective irreducibility follows from the prescribed ordinary
irreducibility and Above, using the explicit published realization input. -/
theorem prescribedMatrices_irreducible
    (hAbove : ∃ f : Representation.IntertwiningMap
      (coordinateScalarExtension cyclotomicClosure.subtype ρ)
      (χ.representation.comp N.subtype), f ≠ 0) :
    IsProjectivelyIrreducible (TensorCoordinates.matrixOperators
      (fun q => matrixUnitMap cyclotomicClosure.subtype (P.prescribedMatrices h χ q))) := by
  letI : Representation.IsIrreducible (coordinateScalarExtension
      cyclotomicClosure.subtype (h.realise χ).representation) :=
    (h.realise χ).scalarExtension_irreducible
  exact CliffordHom.Extension.coordinateMatrices_map_irreducible
    (K := cyclotomicClosure) (m := m) (n := Fin χ.degree) (N := N) (ρ := ρ)
    cyclotomicClosure.subtype P (h.realise χ).representation
    (h.realise_nonzero_normalHom χ hAbove)

/-- The exact mapped tensor is equivalent to the prescribed character's
retained representation, rather than merely to some irreducible representation. -/
def prescribedTensorEquiv
    (hAbove : ∃ f : Representation.IntertwiningMap
      (coordinateScalarExtension cyclotomicClosure.subtype ρ)
      (χ.representation.comp N.subtype), f ≠ 0)
    (A : G → (Matrix m m cyclotomicClosure)ˣ)
    (hA : HasMatrixFactor
      (fun g k => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N k))
      (fun g => (A g : Matrix m m cyclotomicClosure)))
    (hAmat : ∀ g, (A g : Matrix m m cyclotomicClosure) =
      LinearMap.toMatrix' (P.projective g).toLinearMap) :
    Representation.Equiv (P.prescribedTensorRepresentation h χ A hA) χ.representation := by
  letI : Representation.IsIrreducible (coordinateScalarExtension
      cyclotomicClosure.subtype (h.realise χ).representation) :=
    (h.realise χ).scalarExtension_irreducible
  exact (CliffordHom.Extension.mappedMatrixTensorRecoveryEquiv
    (K := cyclotomicClosure) (m := m) (n := Fin χ.degree) (N := N) (ρ := ρ)
    cyclotomicClosure.subtype P (h.realise χ).representation
    (h.realise_nonzero_normalHom χ hAbove) A hA hAmat).trans
      (h.realise χ).equivalence.symm

theorem prescribedTensor_character
    (hAbove : ∃ f : Representation.IntertwiningMap
      (coordinateScalarExtension cyclotomicClosure.subtype ρ)
      (χ.representation.comp N.subtype), f ≠ 0)
    (A : G → (Matrix m m cyclotomicClosure)ˣ)
    (hA : HasMatrixFactor
      (fun g k => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N k))
      (fun g => (A g : Matrix m m cyclotomicClosure)))
    (hAmat : ∀ g, (A g : Matrix m m cyclotomicClosure) =
      LinearMap.toMatrix' (P.projective g).toLinearMap) :
    (P.prescribedTensorRepresentation h χ A hA).character = χ.character :=
  Representation.char_iso (P.prescribedTensorEquiv h χ hAbove A hA hAmat)

end CliffordHom.Extension

namespace CliffordHom.Extension
open ProjectiveCochains MatchedTensorFixedness
variable {G m : Type*} [Group G] [Finite G] [Fintype m] [DecidableEq m]
  {N : Subgroup G} [N.Normal]
  {ρ : Representation cyclotomicClosure N (m → cyclotomicClosure)}
  (P : CliffordHom.Extension N ρ) (h : BrauerRealisationInput G)
  (θ : OrdinaryIrreducibleCharacter N) (χ : OrdinaryIrreducibleCharacter G)
  [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype ρ)]

/-- For the given irreducible normal representation, its ordinary trace and
the literal character-pairing definition of Above yield exact recovery.
No coefficient realization, parameter, or desired tensor trace is supplied. -/
theorem prescribedRecovery_of_liesAbove
    (hρ : (coordinateScalarExtension cyclotomicClosure.subtype ρ).character = θ.character)
    (hAbove : Irr.LiesAbove N.subtype (Irr.ofOrdinary θ) (Irr.ofOrdinary χ))
    (A : G → (Matrix m m cyclotomicClosure)ˣ)
    (hA : HasMatrixFactor
      (fun g k => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N k))
      (fun g => (A g : Matrix m m cyclotomicClosure)))
    (hAmat : ∀ g, (A g : Matrix m m cyclotomicClosure) =
      LinearMap.toMatrix' (P.projective g).toLinearMap) :
    IsProjectivelyIrreducible (TensorCoordinates.matrixOperators
      (fun q => matrixUnitMap cyclotomicClosure.subtype (P.prescribedMatrices h χ q))) ∧
    Nonempty (Representation.Equiv (P.prescribedTensorRepresentation h χ A hA) χ.representation) ∧
    (P.prescribedTensorRepresentation h χ A hA).character = χ.character := by
  have hHom : ∃ f : Representation.IntertwiningMap
      (coordinateScalarExtension cyclotomicClosure.subtype ρ)
      (χ.representation.comp N.subtype), f ≠ 0 := by
    apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      (coordinateScalarExtension cyclotomicClosure.subtype ρ)
      (χ.representation.comp N.subtype)).mp
    change characterInnerProduct
      (coordinateScalarExtension cyclotomicClosure.subtype ρ).character
      (χ.character ∘ N.subtype) ≠ 0
    rw [hρ]
    exact hAbove
  exact ⟨P.prescribedMatrices_irreducible h χ hHom,
    ⟨P.prescribedTensorEquiv h χ hHom A hA hAmat⟩,
    P.prescribedTensor_character h χ hHom A hA hAmat⟩

end CliffordHom.Extension
end Feit

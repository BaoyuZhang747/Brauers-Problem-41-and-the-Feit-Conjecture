import Feit.CyclotomicGaloisIrreducibility
import Feit.InducedConstituentTransportR14

/-! Complex coefficient automorphisms transport actual irreducible characters,
their degrees and the inverse-value character pairing. The retained realization
is mapped directly; no Brauer-realization input or commutation with complex
conjugation is used. -/
noncomputable section
namespace Feit.CoefficientConstituentTransportR21
open InducedConstituentTransportR14

variable {G : Type*} [Group G] [Finite G]

def coefficientRealization (σ : ℂ ≃+* ℂ) (χ : Irr G) :
    OrdinaryIrreducibleCharacter G where
  dimension := χ.realization.dimension
  representation := coordinateScalarExtension σ.toRingHom χ.realization.representation
  irreducible := by
    have hid : coordinateScalarExtension (RingHom.id ℂ)
        χ.realization.representation = χ.realization.representation := by
      apply MonoidHom.ext
      intro g
      change Matrix.toLin' (LinearMap.toMatrix' (χ.realization.representation g)) =
        χ.realization.representation g
      exact Matrix.toLin'_toMatrix' (χ.realization.representation g)
    letI : Representation.IsIrreducible
        (coordinateScalarExtension (RingHom.id ℂ) χ.realization.representation) :=
      hid.symm ▸ χ.realization.irreducible
    exact coordinateScalarExtension_irreducible_of_embedding
      (RingHom.id ℂ) σ.toRingHom χ.realization.representation

def coefficientIrr (σ : ℂ ≃+* ℂ) (χ : Irr G) : Irr G :=
  Irr.ofOrdinary (coefficientRealization σ χ)

theorem coefficientIrr_apply (σ : ℂ ≃+* ℂ) (χ : Irr G) (g : G) :
    coefficientIrr σ χ g = σ (χ g) := by
  change (coordinateScalarExtension σ.toRingHom χ.realization.representation).character g = _
  rw [coordinateScalarExtension_character]
  exact congrArg σ (congrFun χ.realization_character g)

theorem coefficientIrr_degree (σ : ℂ ≃+* ℂ) (χ : Irr G) :
    (coefficientIrr σ χ).degree = χ.degree := by
  rw [coefficientIrr, Irr.degree_ofOrdinary]
  rfl

theorem map_pairing (σ : ℂ ≃+* ℂ) (f h : G → ℂ) :
    σ (characterInnerProduct f h) =
      characterInnerProduct (fun g => σ (f g)) (fun g => σ (h g)) := by
  classical
  unfold characterInnerProduct
  simp only [map_mul, map_inv₀, map_natCast, map_sum]

theorem pairing_coefficient (σ : ℂ ≃+* ℂ) (χ : Irr G) (f : G → ℂ) :
    characterInnerProduct (coefficientIrr σ χ : G → ℂ) (fun g => σ (f g)) =
      σ (characterInnerProduct (χ : G → ℂ) f) := by
  rw [show (coefficientIrr σ χ : G → ℂ) = (fun g => σ (χ g)) from
    funext (coefficientIrr_apply σ χ)]
  exact (map_pairing σ _ f).symm

/-- Actual representation multiplicities are natural numbers and are unchanged. -/
theorem pairing_coefficient_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : ℂ ≃+* ℂ) (χ : Irr G)
    (R : Representation ℂ G V) :
    characterInnerProduct (coefficientIrr σ χ : G → ℂ)
        (fun g => σ (R.character g)) =
      characterInnerProduct (χ : G → ℂ) R.character := by
  rw [pairing_coefficient]
  have h := characterInnerProduct_eq_finrank χ.realization.representation R
  change characterInnerProduct χ.realization.character R.character = _ at h
  rw [Irr.realization_character] at h
  rw [h, map_natCast]

theorem unequal_map (σ : ℂ ≃+* ℂ) (f : G → ℂ)
    (h : UnequalDegreeConstituents f) :
    UnequalDegreeConstituents (fun g => σ (f g)) := by
  obtain ⟨χ, ψ, hdeg, hχ, hψ⟩ := h
  refine ⟨coefficientIrr σ χ, coefficientIrr σ ψ, ?_, ?_, ?_⟩
  · simpa only [coefficientIrr_degree] using hdeg
  · rw [pairing_coefficient]
    exact fun hz => hχ (σ.injective (hz.trans (map_zero σ).symm))
  · rw [pairing_coefficient]
    exact fun hz => hψ (σ.injective (hz.trans (map_zero σ).symm))

theorem unequal_coefficient_iff (σ : ℂ ≃+* ℂ) (f : G → ℂ) :
    UnequalDegreeConstituents (fun g => σ (f g)) ↔ UnequalDegreeConstituents f := by
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using
      unequal_map σ.symm (fun g => σ (f g)) h
  · exact unequal_map σ f

end Feit.CoefficientConstituentTransportR21

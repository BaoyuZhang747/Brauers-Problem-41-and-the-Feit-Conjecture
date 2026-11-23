import Feit.HeckeCoefficientFieldCorrectionR24
import Feit.HeckeIsotypicSimpleCornerR25

/-! The actual character projector descends through the literal coefficient map
and is fixed by every compatible coefficient response. The independent input
below is the elementary central-idempotent consequence of a finite split matrix
decomposition and scalar extension. It contains no group or character. Its
applicability requires the stated splitting-field interpretation; no inhabitant
is asserted for arbitrary fields. No number-field finiteness is required. -/
noncomputable section
namespace Feit.HeckeOriginalProjectorCoefficientFixedR28
open Representation HeckeScalarExtensionR18

section AlgebraInput
variable (L K : Type*) [Field L] [Field K] [Algebra L K] {I : Type*}
  (M : CoxeterMatrix I) (q : I → L)

def SplitCentralIdempotentDescent : Prop :=
  ∀ e : CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)),
    IsIdempotentElem e → (∀ a, Commute e a) →
      e ∈ Set.range (coefficientMap L K M q)
end AlgebraInput

variable {L I G V U : Type*} [Field L] [Algebra L ℂ] [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (M : CoxeterMatrix I) (q : I → L)
  (rho : Representation ℂ G V)
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
    (fun i => algebraMap L ℂ (q i)) ≃ₐ[ℂ] IntertwiningMap rho rho)
  (tau : Representation ℂ G U) [IsIrreducible tau]

/-- One canonical projector is chosen before all coefficient automorphisms.
Its centrality is derived from naturality of the original character projector. -/
theorem exists_common_projector
    (hdesc : SplitCentralIdempotentDescent L ℂ M q)
    (hocc : Feit.characterInnerProduct tau.character rho.character ≠ 0) :
    ∃ (e : CoxeterHeckePresentationR2.Algebra ℂ M (fun i => algebraMap L ℂ (q i)))
      (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧
      Phi e = IsotypicCharacterProjectorR2.intertwiner tau rho ∧
      e ∈ Set.range (coefficientMap L ℂ M q) ∧
      ∀ (sigma : ℂ ≃+* ℂ) (S : V →ₛₗ[sigma.toRingHom] V),
        (∀ c : L, sigma (algebraMap L ℂ c) = algebraMap L ℂ c) →
        (∀ i x, S (Phi (CoxeterHeckePresentationR2.generator ℂ M
          (fun i => algebraMap L ℂ (q i)) i) x) =
          Phi (CoxeterHeckePresentationR2.generator ℂ M
            (fun i => algebraMap L ℂ (q i)) i) (S x)) →
        ∀ x, S (IsotypicCharacterProjectorR2.operator tau rho x) =
          IsotypicCharacterProjectorR2.operator tau rho (S x) := by
  obtain ⟨e, he, hs, hp, _, _⟩ :=
    HeckeIsotypicSimpleCornerR25.exists_simple_corner_of_pairing rho Phi tau hocc
  have hc : ∀ a, Commute e a := by
    intro a
    change e * a = a * e
    apply Phi.injective
    rw [map_mul, map_mul, hp]
    exact IntertwiningMap.ext
      (IsotypicCharacterProjectorR2.operator_natural tau rho rho (Phi a))
  have heL := hdesc e he hc
  refine ⟨e, he, hs, hp, heL, ?_⟩
  intro sigma S hscalar hgen x
  have h := HeckeCoefficientFieldCorrectionR24.definedOver_commutes
    M q rho Phi sigma S hscalar hgen e heL x
  rw [hp] at h
  exact h

end Feit.HeckeOriginalProjectorCoefficientFixedR28

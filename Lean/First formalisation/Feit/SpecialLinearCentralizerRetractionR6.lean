import Feit.SpecialLinearCentralizerCoordinateR6
import Feit.GeneralLinearCentralizerIntegralR6
import Mathlib.Algebra.Ring.Hom.InjSurj

/-! Actual determinant normalization, using one original coordinate, is natural
on commutative rings and fixes the literal SL centralizer. Its universal
coordinate map splits the determinant quotient. Thus the SL coordinate ring
embeds in the actual GL centralizer domain; no abstract kernel connectedness
principle is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCentralizerRetractionR6
open GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open GeneralLinearCentralizerDeterminantR6
open GeneralLinearCentralizerCoordinateR6 SpecialLinearCentralizerCoordinateR6

universe u v z
section Matrices
variable (I : Type u) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type v) [CommRing A]

def normalized (i₀ : I) (g : centralizer I w A) : centralizer I w A :=
  g*(determinantSection I w A i₀ (determinant I w A g))⁻¹

theorem normalized_det (i₀ : I) (g : centralizer I w A) :
    determinant I w A (normalized I w A i₀ g)=1 := by
  rw [normalized,map_mul,map_inv,determinant_section,mul_inv_cancel]

def normalizeSpecial (i₀ : I) (g : centralizer I w A) : specialCentralizer I w A :=
  let h := normalized I w A i₀ g
  ⟨⟨h.val.val,congrArg Units.val (normalized_det I w A i₀ g)⟩,by
    change Matrix.SpecialLinearGroup.toGL _∈centralizer I w A
    have he : Matrix.SpecialLinearGroup.toGL
        (⟨h.val.val,congrArg Units.val (normalized_det I w A i₀ g)⟩:
          Matrix.SpecialLinearGroup I A)=h.val := Units.ext rfl
    rw [he]
    exact h.property⟩

theorem inclusion_normalizeSpecial (i₀ : I) (g : centralizer I w A) :
    specialInclusion I w A (normalizeSpecial I w A i₀ g)=normalized I w A i₀ g :=
  Subtype.ext (Units.ext rfl)

theorem normalizeSpecial_inclusion (i₀ : I) (g : specialCentralizer I w A) :
    normalizeSpecial I w A i₀ (specialInclusion I w A g)=g := by
  apply specialInclusion_injective I w A
  rw [inclusion_normalizeSpecial,normalized]
  have hd : determinant I w A (specialInclusion I w A g)=1 := Units.ext g.val.property
  rw [hd,map_one,inv_one,mul_one]

variable {A} {B : Type z} [CommRing B]

theorem determinant_natural (f : A →+* B) (g : centralizer I w A) :
    determinant I w B (GeneralLinearWeightCentralizerR6.map I w f g)=
      Units.map f.toMonoidHom (determinant I w A g) := by
  apply Units.ext
  exact (f.map_det g.val.val).symm

theorem normalized_natural (f : A →+* B) (i₀ : I) (g : centralizer I w A) :
    GeneralLinearWeightCentralizerR6.map I w f (normalized I w A i₀ g)=
      normalized I w B i₀ (GeneralLinearWeightCentralizerR6.map I w f g) := by
  rw [normalized,normalized,map_mul,map_inv,section_natural,determinant_natural]

theorem normalizeSpecial_natural (f : A →+* B) (i₀ : I) (g : centralizer I w A) :
    specialMap I w f (normalizeSpecial I w A i₀ g)=
      normalizeSpecial I w B i₀ (GeneralLinearWeightCentralizerR6.map I w f g) := by
  apply specialInclusion_injective I w B
  have he : specialInclusion I w B (specialMap I w f (normalizeSpecial I w A i₀ g))=
      GeneralLinearWeightCentralizerR6.map I w f
        (specialInclusion I w A (normalizeSpecial I w A i₀ g)) := Subtype.ext (Units.ext rfl)
  rw [he,inclusion_normalizeSpecial,inclusion_normalizeSpecial,normalized_natural]
end Matrices

variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specialCommRing : CommRing (SpecialRing K I w) := inferInstance
local instance specialAlgebra : Algebra K (SpecialRing K I w) := inferInstance

def quotientSection (i₀ : I) : SpecialRing K I w →ₐ[K] CentralizerRing K I w :=
  fromSpecial K I w (normalizeSpecial I w (CentralizerRing K I w) i₀
    (toCentralizer K I w (AlgHom.id K _)))

set_option maxHeartbeats 800000 in
theorem specialQuotient_section (i₀ : I) :
    (specialQuotient K I w).comp (quotientSection K I w i₀)=AlgHom.id K _ := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv K I w
    (A := SpecialRing K I w)).injective
  change toSpecial K I w ((specialQuotient K I w).comp (quotientSection K I w i₀))=
    toSpecial K I w (AlgHom.id K _)
  rw [toSpecial_comp,quotientSection,toSpecial_fromSpecial,normalizeSpecial_natural]
  have hu : GeneralLinearWeightCentralizerR6.map I w (specialQuotient K I w).toRingHom
      (toCentralizer K I w (AlgHom.id K (CentralizerRing K I w)))=
      specialInclusion I w (SpecialRing K I w) (toSpecial K I w (AlgHom.id K _)) := by
    rw [← toCentralizer_comp,AlgHom.comp_id]
    apply Subtype.ext
    exact (toSpecial_toGL K I w (AlgHom.id K _)).symm
  rw [hu,normalizeSpecial_inclusion]

theorem quotientSection_injective (i₀ : I) : Function.Injective (quotientSection K I w i₀) := by
  apply Function.LeftInverse.injective (g := specialQuotient K I w)
  intro x
  exact DFunLike.congr_fun (specialQuotient_section K I w i₀) x

theorem specialRing_isDomain [IsDomain K] (i₀ : I) : IsDomain (SpecialRing K I w) :=
  Function.Injective.isDomain (quotientSection K I w i₀) (quotientSection_injective K I w i₀)

end Feit.SpecialLinearCentralizerRetractionR6

import Feit.SpecialLinearCentralizerRetractionR6
import Feit.SpecialLinearCentralizerSchemeR6
import Feit.SpecialLinearLaurentCentralizerR6

/-! The actual SL cocharacter-centralizer scheme has a regular determinant
normalization retraction from the GL centralizer. The split coordinate quotient
proves integrality and connectedness over a domain when an original index is
chosen. Balanced weights identify its points with the literal SL centralizer of
the Laurent cocharacter. No reductivity or Levi identification is made. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCentralizerIntegralR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearCentralizerRetractionR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specialCommRing : CommRing (SpecialRing K I w) := inferInstance
local instance specialAlgebra : Algebra K (SpecialRing K I w) := inferInstance

/-- Regular determinant normalization; this map is not asserted to be a group homomorphism. -/
def retraction (i₀ : I) :
    (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X ⟶ (specialGroup K I w).X :=
  (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (quotientSection K I w i₀)).op

set_option maxHeartbeats 800000 in
theorem inclusion_retraction (i₀ : I) :
    (inclusion K I w).hom.hom ≫ retraction K I w i₀=𝟙 (specialGroup K I w).X := by
  change (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (specialQuotient K I w)).op ≫
    (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (quotientSection K I w i₀)).op=_
  rw [← Functor.map_comp]
  have he : (CommAlgCat.ofHom (specialQuotient K I w)).op ≫
      (CommAlgCat.ofHom (quotientSection K I w i₀)).op=𝟙 (op (CommAlgCat.of K (SpecialRing K I w))) := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact specialQuotient_section K I w i₀
  rw [he]
  exact (algSpec (CommRingCat.of K)).map_id _

set_option maxHeartbeats 800000 in
theorem retraction_point (i₀ : I) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    pointEquiv K I w A (f ≫ retraction K I w i₀)=
      normalizeSpecial I w A i₀ (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f) := by
  rw [pointEquiv_apply,GeneralLinearCentralizerSchemeR6.pointEquiv_apply]
  unfold coordinatePullback
  change toSpecial K I w
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom (quotientSection K I w i₀)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  change toSpecial K I w
    ((GeneralLinearCentralizerSchemeR6.coordinatePullback K I w A f).comp
      (quotientSection K I w i₀))=_
  rw [toSpecial_comp,quotientSection,toSpecial_fromSpecial,normalizeSpecial_natural,
    ← GeneralLinearCentralizerCoordinateR6.toCentralizer_comp,AlgHom.comp_id]

theorem special_isIntegral [IsDomain K] (i₀ : I) :
    IsIntegral (specialGroup K I w).X.left := by
  let := specialRing_isDomain K I w i₀
  change IsIntegral (Spec (CommRingCat.of (SpecialRing K I w)))
  infer_instance

theorem special_irreducible [IsDomain K] (i₀ : I) :
    IrreducibleSpace (specialGroup K I w).X.left := by
  let := special_isIntegral K I w i₀
  infer_instance

theorem special_connected [IsDomain K] (i₀ : I) :
    ConnectedSpace (specialGroup K I w).X.left := by
  let := special_irreducible K I w i₀
  infer_instance

/-- Actual SL centralization of the universal Laurent cocharacter. -/
def balancedPointEquiv (hw : ∑ i,w i=0) (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) ≃*
      (Subgroup.centralizer ({SpecialLinearLaurentCentralizerR6.coordinates I w A hw}:
        Set (Matrix.SpecialLinearGroup I (LaurentPolynomial A)))).comap
          (Matrix.SpecialLinearGroup.map LaurentPolynomial.C) :=
  (pointEquiv K I w A).trans
    (MulEquiv.subgroupCongr (SpecialLinearLaurentCentralizerR6.centralizer_comap I w A hw).symm)

end Feit.SpecialLinearCentralizerIntegralR6

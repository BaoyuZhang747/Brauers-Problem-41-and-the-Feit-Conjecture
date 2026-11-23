import Feit.SpecialLinearSplitBaseChangeR7
import Feit.SpecialLinearCentralizerIntegralR6
import Feit.AffineFiniteProductInjectionR8

/-! The literal finite product of SL schemes is integral over a field.
The coordinate proof inducts through actual tensor products: adding one SL
factor is scalar extension of its coordinate ring to the preceding domain,
where the existing determinant-normalization retraction proves integrality.
Empty products are included. A chosen matrix index records positive rank.
No geometric-reducedness or product-domain input is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearFiniteProductIntegralR8
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
variable (K I : Type) [Field K] [Fintype I] [DecidableEq I] (i₀ : I)

local notation "SLRing" => SpecialRing K I (fun _=>0)
local instance specialCommRing : CommRing SLRing := SpecialLinearSplitPointsR7.rationalCommRing I K
local instance specialAlgebra : Algebra K SLRing := inferInstance

abbrev coordinateObject : (CommAlgCat K)ᵒᵖ := op (CommAlgCat.of K SLRing)

abbrev productCoordinate (J : Type) [Fintype J] : CommAlgCat K :=
  unop (∏ᶜ fun _ : J=>coordinateObject K I)

include i₀ in
/-- One genuine SL tensor factor over any domain algebra. -/
theorem tensor_domain (A : Type) [CommRing A] [Algebra K A] [IsDomain A] :
    IsDomain (A ⊗[K] SLRing) := by
  letI := SpecialLinearCentralizerRetractionR6.specialRing_isDomain A I (fun _=>0) i₀
  exact MulEquiv.isDomain (SpecialRing A I (fun _=>0))
    (SpecialLinearSplitBaseChangeR7.equiv I I K A (Equiv.refl I)
      (1:Matrix.GeneralLinearGroup I A)).toMulEquiv

private def emptyCoordinateIso {J : Type} [Fintype J] [IsEmpty J]
    (A : J → (CommAlgCat K)ᵒᵖ) : (∏ᶜ A) ≅ op (CommAlgCat.of K K) where
  hom := ((CommAlgCat.isInitialSelf (R:=K)).to (unop (∏ᶜ A))).op
  inv := Pi.lift (fun j=>isEmptyElim j)
  hom_inv_id := by apply Pi.hom_ext; intro j; exact isEmptyElim j
  inv_hom_id := by
    apply Quiver.Hom.unop_inj
    exact (CommAlgCat.isInitialSelf (R:=K)).hom_ext _ _

include i₀ in
/-- The actual categorical coproduct coordinate ring is a domain. -/
theorem coordinateProduct_domain (J : Type) [Fintype J] :
    IsDomain (productCoordinate K I J) := by
  classical
  refine Fintype.induction_empty_option
    (P:=fun J _=>IsDomain (productCoordinate K I J)) ?_ ?_ ?_ J
  · intro J T _ e ih
    letI : Fintype J := Fintype.ofEquiv T e.symm
    letI : IsDomain (productCoordinate K I J) := ih
    let E := Pi.reindex e (fun _ : T=>coordinateObject K I)
    let f : productCoordinate K I T →ₐ[K] productCoordinate K I J := E.hom.unop.hom
    exact Function.Injective.isDomain (α:=productCoordinate K I J)
      (β:=productCoordinate K I T) f
      (ConcreteCategory.bijective_of_isIso E.hom.unop).1
  · let E := emptyCoordinateIso K (fun _ : PEmpty=>coordinateObject K I)
    exact Function.Injective.isDomain E.inv.unop.hom
      (ConcreteCategory.bijective_of_isIso E.inv.unop).1
  · intro J _ ih
    let A := productCoordinate K I J
    letI : IsDomain A := ih
    letI : IsDomain (A ⊗[K] SLRing) := tensor_domain K I i₀ A
    letI : IsDomain (SLRing ⊗[K] A) := MulEquiv.isDomain (A ⊗[K] SLRing)
      (Algebra.TensorProduct.comm K SLRing A).toMulEquiv
    let E := FiniteProductMorphismPropertyR8.optionIso
      (fun _ : Option J=>coordinateObject K I) ≪≫
        (AffineFiniteProductInjectionR8.binaryIso K (coordinateObject K I)
          (op A)).symm
    exact Function.Injective.isDomain E.inv.unop.hom
      (ConcreteCategory.bijective_of_isIso E.inv.unop).1

include i₀ in
/-- Integrality of the literal product group scheme, not a product of point sets. -/
theorem product_integral (J : Type) [Fintype J] :
    IsIntegral (∏ᶜ fun _ : J=>specialGroup K I (fun _=>0)).X.left := by
  letI := coordinateProduct_domain K I i₀ J
  let E : (∏ᶜ fun _ : J=>specialGroup K I (fun _=>0)).X ≅
      (algSpec (CommRingCat.of K)).obj (∏ᶜ fun _ : J=>coordinateObject K I) :=
    GroupSchemeFiniteProductGeometryR8.overIso K J (fun _=>specialGroup K I (fun _=>0)) ≪≫
      (AffineFiniteProductInjectionR8.specProductIso K J
        (fun _=>coordinateObject K I)).symm
  let e := (Over.forget (Spec (CommRingCat.of K))).mapIso E
  have hIntegral : IsIntegral ((algSpec (CommRingCat.of K)).obj
      (∏ᶜ fun _ : J=>coordinateObject K I)).left := by
    change IsIntegral (Spec (CommRingCat.of (productCoordinate K I J)))
    infer_instance
  exact @IsIntegral.of_isIso _ _ hIntegral e.inv (Iso.isIso_inv e)

include i₀ in
theorem product_reduced (J : Type) [Fintype J] :
    IsReduced (∏ᶜ fun _ : J=>specialGroup K I (fun _=>0)).X.left := by
  letI := product_integral K I i₀ J
  infer_instance

end Feit.SpecialLinearFiniteProductIntegralR8

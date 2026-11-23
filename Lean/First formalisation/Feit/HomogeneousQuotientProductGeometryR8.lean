import Feit.AlgebraicHomogeneousQuotientStatementR8

/-! Finite type and separatedness of the actual product of homogeneous
quotients. These are derived by base change and composition on the literal
scheme morphisms; no quotient, orbit or Lang-locus existence is assumed.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.Obj
namespace Feit.HomogeneousQuotientProductGeometryR8
universe u
variable (k : Type u) [Field k]
variable (X Y : Over (Spec (CommRingCat.of k)))

theorem product_hom : (X ⨯ Y).hom = (Over.prodLeftIsoPullback X Y).hom ≫
    pullback.fst X.hom Y.hom ≫ X.hom := by
  rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst]
  exact (prod.fst : X ⨯ Y ⟶ X).w.symm

theorem product_locallyOfFiniteType (hX : LocallyOfFiniteType X.hom)
    (hY : LocallyOfFiniteType Y.hom) : LocallyOfFiniteType (X ⨯ Y).hom := by
  letI := hX
  letI := hY
  rw [product_hom]
  infer_instance

theorem product_quasiCompact (hX : QuasiCompact X.hom)
    (hY : QuasiCompact Y.hom) : QuasiCompact (X ⨯ Y).hom := by
  letI := hX
  letI := hY
  rw [product_hom]
  infer_instance

theorem product_closedDiagonal (hX : IsClosedImmersion (pullback.diagonal X.hom))
    (hY : IsClosedImmersion (pullback.diagonal Y.hom)) :
    IsClosedImmersion (pullback.diagonal (X ⨯ Y).hom) := by
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  rw [product_hom]
  change P.diagonal ((Over.prodLeftIsoPullback X Y).hom ≫
    pullback.fst X.hom Y.hom ≫ X.hom)
  exact P.diagonal.comp_mem _ _ (P.diagonal.of_isIso _)
    (P.diagonal.comp_mem _ _ (P.diagonal.pullback_fst X.hom Y.hom hY) hX)

end Feit.HomogeneousQuotientProductGeometryR8

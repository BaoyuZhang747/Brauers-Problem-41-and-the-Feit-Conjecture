import Feit.SourceUnitaryLowerFGraphFunctorR7
import Feit.SourceUnitaryLowerOriginalGraphR7
import Feit.QuadraticUnitarySubalgebraSchemeR7

/-! The SAME original corrected graph is represented by genuine ambient
and lower unitary F-group-scheme automorphisms. Their action on every
commutative F-algebra is the proved matrix action, and the actual closed
subgroup inclusion commutes. No scheme-action comparison is supplied. -/

noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerGraphSchemeR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open SourceUnitaryLowerTensorComparisonR7 SourceUnitaryLowerFGraphR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local instance specMonoidal : (algSpec (CommRingCat.of F)).Monoidal :=
  (braidedAlgSpec (R:=CommRingCat.of F)).toMonoidal

namespace Ambient
open QuadraticUnitaryHopfR7

def pointsIso : points (Fin n) F K hquad ≅ points (Fin n) F K hquad :=
  NatIso.ofComponents (fun A=>(ambientGraph F L d n lam hn hLang K hquad e z hgraph A.unop.unop).toMonCatIso)
    (fun f=>MonCat.hom_ext (MonoidHom.ext (fun g=>
      (ambientGraph_natural F L d n lam hn hLang K hquad e z hgraph _ _ f.unop.unop.hom g).symm)))

def representedPointsIso : yonedaMon.obj (Mon.mk (coordinateObject (Fin n) F K hquad)) ≅
    yonedaMon.obj (Mon.mk (coordinateObject (Fin n) F K hquad)) :=
  yonedaMonObjIsoOfRepresentableBy (coordinateObject (Fin n) F K hquad)
    (points (Fin n) F K hquad) (represented (Fin n) F K hquad) ≪≫
  pointsIso F L d n lam hn hLang K hquad e z hgraph ≪≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject (Fin n) F K hquad)
    (points (Fin n) F K hquad) (represented (Fin n) F K hquad)).symm

def coordinateMonIso : Mon.mk (coordinateObject (Fin n) F K hquad) ≅
    Mon.mk (coordinateObject (Fin n) F K hquad) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso F L d n lam hn hLang K hquad e z hgraph)

def coordinateGroupIso : Grp.mk (coordinateObject (Fin n) F K hquad) ≅
    Grp.mk (coordinateObject (Fin n) F K hquad) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat F)ᵒᵖ)).preimageIso
    (coordinateMonIso F L d n lam hn hLang K hquad e z hgraph)

theorem coordinateGroupIso_point (A : CommAlgCat F)
    (f : op A ⟶ coordinateObject (Fin n) F K hquad) :
    pointMulEquiv (Fin n) F K hquad A
      (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    ambientGraph F L d n lam hn hLang K hquad e z hgraph A
      (pointMulEquiv (Fin n) F K hquad A f) := by
  have hh := congrArg (fun α=>((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage
      (representedPointsIso F L d n lam hn hLang K hquad e z hgraph).hom)
  change (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    (pointMulEquiv (Fin n) F K hquad A).symm
      (ambientGraph F L d n lam hn hLang K hquad e z hgraph A
        (pointMulEquiv (Fin n) F K hquad A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

def schemeIso : QuadraticUnitaryAffineR7.group (Fin n) F K hquad ≅
    QuadraticUnitaryAffineR7.group (Fin n) F K hquad :=
  ((algSpec (CommRingCat.of F)).mapGrp).mapIso
    (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph)

theorem schemeIso_point (A : CommAlgCat F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitaryAffineR7.group (Fin n) F K hquad).X) :
    QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad A
      (f ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    ambientGraph F L d n lam hn hLang K hquad e z hgraph A
      (QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad A f) := by
  change pointMulEquiv (Fin n) F K hquad A
    ((algSpec.fullyFaithful (R:=CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map
        (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point F L d n lam hn hLang K hquad e z hgraph A _

theorem schemeIso_original (g : CenteredStandardUnitaryGroupR3.standardGU F K hquad n) :
    QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)
      ((QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)).symm
        (QuadraticUnitaryOriginalEquivalenceR7.equivGU F K hquad n g) ≫
          (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    QuadraticUnitaryOriginalEquivalenceR7.equivGU F K hquad n
      (SourceUnitaryRationalGraphSubgroupR6.graphAction F L d n lam hn hLang K hquad e z hgraph g) := by
  rw [schemeIso_point,MulEquiv.apply_symm_apply]
  exact SourceUnitaryLowerFGraphOriginalR7.original_F_point F L d n lam hn hLang K hquad e z hgraph g

end Ambient

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

namespace Lower
open QuadraticUnitarySubalgebraHopfR7

def pointsIso : points (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≅
    points (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) :=
  NatIso.ofComponents (fun A=>(graph F L d n lam hn hLang K hquad e z hgraph A.unop.unop hDescent).toMonCatIso)
    (fun f=>MonCat.hom_ext (MonoidHom.ext (fun g=>
      (graph_natural F L d n lam hn hLang K hquad e z hgraph _ _ f.unop.unop.hom hDescent g).symm)))

def representedPointsIso :
    yonedaMon.obj (Mon.mk (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))) ≅
    yonedaMon.obj (Mon.mk (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))) :=
  yonedaMonObjIsoOfRepresentableBy (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))
    (points (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))
    (represented (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) ≪≫
  pointsIso F L d n lam hn hLang K hquad e z hgraph hDescent ≪≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))
    (points (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))
    (represented (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph))).symm

def coordinateMonIso :
    Mon.mk (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) ≅
    Mon.mk (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso F L d n lam hn hLang K hquad e z hgraph hDescent)

def coordinateGroupIso :
    Grp.mk (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) ≅
    Grp.mk (coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat F)ᵒᵖ)).preimageIso
    (coordinateMonIso F L d n lam hn hLang K hquad e z hgraph hDescent)

theorem coordinateGroupIso_point (A : CommAlgCat F)
    (f : op A ⟶ coordinateObject (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :
    pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
      (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    graph F L d n lam hn hLang K hquad e z hgraph A hDescent
      (pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A f) := by
  have hh := congrArg (fun α=>((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage
      (representedPointsIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom)
  change (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    (pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A).symm
      (graph F L d n lam hn hLang K hquad e z hgraph A hDescent
        (pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

def schemeIso :
    QuadraticUnitarySubalgebraSchemeR7.group (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≅
    QuadraticUnitarySubalgebraSchemeR7.group (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) :=
  ((algSpec (CommRingCat.of F)).mapGrp).mapIso
    (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent)

theorem schemeIso_point (A : CommAlgCat F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSchemeR7.group (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)).X) :
    QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
      (f ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    graph F L d n lam hn hLang K hquad e z hgraph A hDescent
      (QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A f) := by
  change pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
    ((algSpec.fullyFaithful (R:=CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map
        (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point F L d n lam hn hLang K hquad e z hgraph hDescent A _

theorem inclusion_square :
    (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom ≫
      QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)=
    QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≫
      (Ambient.schemeIso F L d n lam hn hLang K hquad e z hgraph).hom := by
  apply Grp.hom_ext
  apply (QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad
    (CommAlgCat.of F (QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph)))).injective
  change QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad _
    ((𝟙 _ ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom) ≫
      (QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom)=
    QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad _
      ((𝟙 _ ≫ (QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom) ≫
        (Ambient.schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)
  conv_lhs =>
    rw [QuadraticUnitarySubalgebraSchemeR7.inclusion_point (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph),
      schemeIso_point F L d n lam hn hLang K hquad e z hgraph hDescent]
  conv_rhs =>
    rw [Ambient.schemeIso_point F L d n lam hn hLang K hquad e z hgraph,
      QuadraticUnitarySubalgebraSchemeR7.inclusion_point (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph)]
  rfl

theorem schemeIso_original
    (g : SourceUnitaryRationalGraphSubgroupR6.subgroupL F L d n lam hn hLang K hquad e z hgraph) :
    QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) (CommAlgCat.of F F)
      ((QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) (CommAlgCat.of F F)).symm
        (SourceUnitaryLowerOriginalPointsR7.originalEquiv F L d n lam hn hLang K hquad e
          (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) g) ≫
            (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    SourceUnitaryLowerOriginalPointsR7.originalEquiv F L d n lam hn hLang K hquad e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
      (SourceUnitaryLowerOriginalGraphR7.graph F L d n lam hn hLang K hquad e z hgraph g) := by
  rw [schemeIso_point,MulEquiv.apply_symm_apply]
  exact SourceUnitaryLowerOriginalGraphR7.originalEquiv_graph F L d n lam hn hLang K hquad e z hgraph hDescent g

end Lower
end Feit.SourceUnitaryLowerGraphSchemeR7

import Feit.SourceUnitaryLowerGraphSchemeR7
import Feit.QuadraticUnitarySubalgebraSpecialSchemeR7

/-! The SAME corrected graph is represented on the actual determinant-one
lower unitary F-group scheme. Its inclusion into the lower GU scheme and
its original finite SU point formula commute literally. -/

noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerSpecialGraphSchemeR7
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

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

open QuadraticUnitarySubalgebraSpecialHopfR7

local instance lowerCommRing : CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing
    (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing (Fin n) F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph)))

local instance specialCommRing : CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing
    (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing
    (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ⧸
      QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal
        (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)))

def pointsIso : points (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≅
    points (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) :=
  NatIso.ofComponents (fun A=>(specialGraph F L d n lam hn hLang K hquad e z hgraph A.unop.unop hDescent).toMonCatIso)
    (fun f=>MonCat.hom_ext (MonoidHom.ext (fun g=>
      (specialGraph_natural F L d n lam hn hLang K hquad e z hgraph _ _ f.unop.unop.hom hDescent g).symm)))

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
    specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent
      (pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A f) := by
  have hh := congrArg (fun α=>((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage
      (representedPointsIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom)
  change (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    (pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A).symm
      (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent
        (pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

def schemeIso :
    QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≅
    QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) :=
  ((algSpec (CommRingCat.of F)).mapGrp).mapIso
    (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent)

theorem schemeIso_point (A : CommAlgCat F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)).X) :
    QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
      (f ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent
      (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A f) := by
  change pointMulEquiv (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
    ((algSpec.fullyFaithful (R:=CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map
        (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point F L d n lam hn hLang K hquad e z hgraph hDescent A _

theorem inclusion_square :
    (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom ≫
      QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)=
    QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≫
      (SourceUnitaryLowerGraphSchemeR7.Lower.schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom := by
  apply Grp.hom_ext
  apply (QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad
    (rationalAlgebra F L d n lam hn hLang K e z hgraph)
    (CommAlgCat.of F (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph)))).injective
  change QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad _ _
    ((𝟙 _ ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom) ≫
      (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom)=
    QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad _ _
      ((𝟙 _ ≫ (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom) ≫
        (SourceUnitaryLowerGraphSchemeR7.Lower.schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)
  let A : CommAlgCat F := CommAlgCat.of F
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph))
  have hl := (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion_point (Fin n) F K hquad
    (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
      (𝟙 _ ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)).trans
    (congrArg (QuadraticUnitarySubalgebraSpecialR7.inclusion (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A)
        (schemeIso_point F L d n lam hn hLang K hquad e z hgraph hDescent A (𝟙 _)))
  have hr := (SourceUnitaryLowerGraphSchemeR7.Lower.schemeIso_point
    F L d n lam hn hLang K hquad e z hgraph hDescent A
      (𝟙 _ ≫ (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom)).trans
    (congrArg (graph F L d n lam hn hLang K hquad e z hgraph A hDescent)
      (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion_point (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) A (𝟙 _)))
  exact hl.trans hr.symm

theorem schemeIso_original
    (g : SourceUnitaryRationalGraphSubgroupR6.subgroupM F L d n lam hn hLang K hquad e z hgraph) :
    QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) (CommAlgCat.of F F)
      ((QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) (CommAlgCat.of F F)).symm
        (SourceUnitaryLowerOriginalPointsR7.originalSpecialEquiv F L d n lam hn hLang K hquad e
          (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) g) ≫
            (schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)=
    SourceUnitaryLowerOriginalPointsR7.originalSpecialEquiv F L d n lam hn hLang K hquad e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
      (SourceUnitaryLowerOriginalGraphR7.specialGraph F L d n lam hn hLang K hquad e z hgraph g) := by
  rw [schemeIso_point,MulEquiv.apply_symm_apply]
  exact SourceUnitaryLowerOriginalGraphR7.originalSpecialEquiv_graph F L d n lam hn hLang K hquad e z hgraph hDescent g

end Feit.SourceUnitaryLowerSpecialGraphSchemeR7

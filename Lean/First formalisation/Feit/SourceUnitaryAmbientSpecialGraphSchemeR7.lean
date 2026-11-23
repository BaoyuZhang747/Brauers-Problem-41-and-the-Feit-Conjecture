import Feit.SourceUnitaryLowerSpecialGraphSchemeR7
import Feit.QuadraticUnitarySubalgebraSpecialInclusionR7

/-! The SAME original corrected graph acts on the actual ambient SU F-group
scheme. Both its determinant-one inclusion into GU and the descended lower
SU inclusion commute with the constructed actions on every algebra. -/

noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryAmbientSpecialGraphSchemeR7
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

open QuadraticUnitarySubalgebraSpecialHopfR7

local instance lowerCommRing : CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing
    (Fin n) F K hquad ⊤) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing (Fin n) F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal (Fin n) F K hquad
      ⊤))

local instance specialCommRing : CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing
    (Fin n) F K hquad ⊤) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing
    (Fin n) F K hquad ⊤ ⧸
      QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal
        (Fin n) F K hquad ⊤))

def topGraph (A : Type) [CommRing A] [Algebra F A] :
    MulAut (QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad ⊤ A) :=
  (QuadraticUnitarySubalgebraTopR7.specialPointEquiv (Fin n) F K hquad A).trans
    ((ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A).trans
      (QuadraticUnitarySubalgebraTopR7.specialPointEquiv (Fin n) F K hquad A).symm)

theorem topGraph_val (A : Type) [CommRing A] [Algebra F A]
    (g : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad ⊤ A) :
    (topGraph F L d n lam hn hLang K hquad e z hgraph A g).val=
      ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

theorem topGraph_natural (A B : Type) [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (f : A→ₐ[F]B)
    (g : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad ⊤ A) :
    QuadraticUnitarySubalgebraSpecialR7.map (Fin n) F K hquad ⊤ A B f
      (topGraph F L d n lam hn hLang K hquad e z hgraph A g)=
    topGraph F L d n lam hn hLang K hquad e z hgraph B
      (QuadraticUnitarySubalgebraSpecialR7.map (Fin n) F K hquad ⊤ A B f g) := by
  apply Subtype.ext
  exact ambientSpecialGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

def pointsIso : points (Fin n) F K hquad ⊤ ≅
    points (Fin n) F K hquad ⊤ :=
  NatIso.ofComponents (fun A=>(topGraph F L d n lam hn hLang K hquad e z hgraph A.unop.unop).toMonCatIso)
    (fun f=>MonCat.hom_ext (MonoidHom.ext (fun g=>
      (topGraph_natural F L d n lam hn hLang K hquad e z hgraph _ _ f.unop.unop.hom g).symm)))

def representedPointsIso :
    yonedaMon.obj (Mon.mk (coordinateObject (Fin n) F K hquad ⊤)) ≅
    yonedaMon.obj (Mon.mk (coordinateObject (Fin n) F K hquad ⊤)) :=
  yonedaMonObjIsoOfRepresentableBy (coordinateObject (Fin n) F K hquad ⊤)
    (points (Fin n) F K hquad ⊤)
    (represented (Fin n) F K hquad ⊤) ≪≫
  pointsIso F L d n lam hn hLang K hquad e z hgraph ≪≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject (Fin n) F K hquad ⊤)
    (points (Fin n) F K hquad ⊤)
    (represented (Fin n) F K hquad ⊤)).symm

def coordinateMonIso :
    Mon.mk (coordinateObject (Fin n) F K hquad ⊤) ≅
    Mon.mk (coordinateObject (Fin n) F K hquad ⊤) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso F L d n lam hn hLang K hquad e z hgraph)

def coordinateGroupIso :
    Grp.mk (coordinateObject (Fin n) F K hquad ⊤) ≅
    Grp.mk (coordinateObject (Fin n) F K hquad ⊤) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat F)ᵒᵖ)).preimageIso
    (coordinateMonIso F L d n lam hn hLang K hquad e z hgraph)

theorem coordinateGroupIso_point (A : CommAlgCat F)
    (f : op A ⟶ coordinateObject (Fin n) F K hquad ⊤) :
    pointMulEquiv (Fin n) F K hquad ⊤ A
      (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    topGraph F L d n lam hn hLang K hquad e z hgraph A
      (pointMulEquiv (Fin n) F K hquad ⊤ A f) := by
  have hh := congrArg (fun α=>((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage
      (representedPointsIso F L d n lam hn hLang K hquad e z hgraph).hom)
  change (f ≫ (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    (pointMulEquiv (Fin n) F K hquad ⊤ A).symm
      (topGraph F L d n lam hn hLang K hquad e z hgraph A
        (pointMulEquiv (Fin n) F K hquad ⊤ A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

def schemeIso :
    QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad ≅
    QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad :=
  ((algSpec (CommRingCat.of F)).mapGrp).mapIso
    (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph)

theorem raw_schemeIso_point (A : CommAlgCat F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad).X) :
    QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad ⊤ A
      (f ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    topGraph F L d n lam hn hLang K hquad e z hgraph A
      (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad ⊤ A f) := by
  change pointMulEquiv (Fin n) F K hquad ⊤ A
    ((algSpec.fullyFaithful (R:=CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map
        (coordinateGroupIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point F L d n lam hn hLang K hquad e z hgraph A _

theorem schemeIso_point (A : CommAlgCat F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad).X) :
    QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad A
      (f ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A
      (QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad A f) := by
  exact congrArg Subtype.val
    (raw_schemeIso_point F L d n lam hn hLang K hquad e z hgraph A f)

theorem inclusion_square :
    (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom ≫
      QuadraticSpecialUnitaryAffineR7.inclusion (Fin n) F K hquad=
    QuadraticSpecialUnitaryAffineR7.inclusion (Fin n) F K hquad ≫
      (SourceUnitaryLowerGraphSchemeR7.Ambient.schemeIso F L d n lam hn hLang K hquad e z hgraph).hom := by
  apply Grp.hom_ext
  apply (QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad
    (CommAlgCat.of F (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad ⊤))).injective
  change QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad _
    ((𝟙 _ ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom) ≫
      (QuadraticSpecialUnitaryAffineR7.inclusion (Fin n) F K hquad).hom.hom)=
    QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad _
      ((𝟙 _ ≫ (QuadraticSpecialUnitaryAffineR7.inclusion (Fin n) F K hquad).hom.hom) ≫
        (SourceUnitaryLowerGraphSchemeR7.Ambient.schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)
  let A : CommAlgCat F := CommAlgCat.of F
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad ⊤)
  have hl := (QuadraticSpecialUnitaryAffineR7.inclusion_point (Fin n) F K hquad A
    (𝟙 _ ≫ (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)).trans
      (congrArg Subtype.val (schemeIso_point F L d n lam hn hLang K hquad e z hgraph A (𝟙 _)))
  have hr := (SourceUnitaryLowerGraphSchemeR7.Ambient.schemeIso_point
    F L d n lam hn hLang K hquad e z hgraph A
      (𝟙 _ ≫ (QuadraticSpecialUnitaryAffineR7.inclusion (Fin n) F K hquad).hom.hom)).trans
    (congrArg (ambientGraph F L d n lam hn hLang K hquad e z hgraph A)
      (QuadraticSpecialUnitaryAffineR7.inclusion_point (Fin n) F K hquad A (𝟙 _)))
  exact hl.trans hr.symm

theorem schemeIso_original (g : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) :
    QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)
      ((QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)).symm
        (QuadraticUnitaryOriginalEquivalenceR7.equivSU F K hquad n g) ≫
          (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)=
    QuadraticUnitaryOriginalEquivalenceR7.equivSU F K hquad n
      (SourceUnitaryRationalSpecialActionsR6.graphSpecial F L d n lam hn hLang K hquad e z hgraph g) := by
  rw [schemeIso_point,MulEquiv.apply_symm_apply]
  exact SourceUnitaryLowerFGraphOriginalR7.original_special_F_point F L d n lam hn hLang K hquad e z hgraph g

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local instance sourceLowerCommRing : CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing
    (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing (Fin n) F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph)))

local instance sourceSpecialCommRing : CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing
    (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing
    (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph) ⧸
      QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal
        (Fin n) F K hquad (rationalAlgebra F L d n lam hn hLang K e z hgraph)))

theorem lower_inclusion_square :
    (SourceUnitaryLowerSpecialGraphSchemeR7.schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom ≫
      QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph)=
    QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) ≫
      (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom := by
  apply Grp.hom_ext
  apply (QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad
    (CommAlgCat.of F (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph)))).injective
  change QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad _
    ((𝟙 _ ≫ (SourceUnitaryLowerSpecialGraphSchemeR7.schemeIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom) ≫
      (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom)=
    QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad _
      ((𝟙 _ ≫ (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom) ≫
          (schemeIso F L d n lam hn hLang K hquad e z hgraph).hom.hom.hom)
  let A : CommAlgCat F := CommAlgCat.of F
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph))
  have hl := (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion_point (Fin n) F K hquad
    (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
      (𝟙 _ ≫ (SourceUnitaryLowerSpecialGraphSchemeR7.schemeIso
        F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom)).trans
    (congrArg Subtype.val (SourceUnitaryLowerSpecialGraphSchemeR7.schemeIso_point
      F L d n lam hn hLang K hquad e z hgraph hDescent A (𝟙 _)))
  have hr := (schemeIso_point F L d n lam hn hLang K hquad e z hgraph A
    (𝟙 _ ≫ (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph)).hom.hom)).trans
    (congrArg (ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A)
      (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion_point (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) A (𝟙 _)))
  exact hl.trans hr.symm

end Feit.SourceUnitaryAmbientSpecialGraphSchemeR7

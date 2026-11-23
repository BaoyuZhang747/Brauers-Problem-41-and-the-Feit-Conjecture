import Feit.SourceUnitaryWeightSplitCoordinatesR8
import Feit.SourceUnitaryLowerSpecialSchemeR7
import Feit.ScalarExtensionHopfPullbackR7
import Feit.SourceUnitarySpecialInclusionCoordinatesR7
import Feit.QuadraticSpecialUnitarySplitGroupR7
import Feit.ScalarExtensionCoordinateNaturalityR7
import Feit.ClassicalSpecialLinearLeviPresentationR7
import Feit.SourceUnitaryCentralizerLangR7

/-! The actual original quadratic lower F-group for arbitrary balanced,
Frobenius-stable weights has a classical determinant-one block presentation.
Both categorical base changes and the ambient inclusion are derived from
the SAME e and Lang matrix. In particular this covers the all-orbit weights
without assuming that a graph correction exists. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWeightLeviPresentationR8.BaseChange
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "J" => Fin n
local notation "W" => SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam w
local notation "B₀" => SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w
local notation "R" => SourceUnitaryWeightSplitPointsR8.RationalRing F L d n lam hn hLang K hquad e w
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W
local instance sourceCommRing : CommRing R :=
  SourceUnitaryWeightSplitPointsR8.rationalCommRing F L d n lam hn hLang K hquad e w
local instance baseCommRing : CommRing
    (SourceUnitaryWeightSplitPointsR8.BaseRing F L d n lam hn hLang K hquad e w) :=
  SourceUnitaryWeightSplitPointsR8.baseCommRing F L d n lam hn hLang K hquad e w
local instance baseNonAssocSemiring : NonAssocSemiring
    (SourceUnitaryWeightSplitPointsR8.BaseRing F L d n lam hn hLang K hquad e w) :=
  (SourceUnitaryWeightSplitPointsR8.baseCommRing F L d n lam hn hLang K hquad e w).toNonAssocSemiring

def pullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀)

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def groupIso : pullbackGroup F L d n lam hn hLang K hquad e w ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L J W :=
  ScalarExtensionHopfPullbackR7.groupIso F L R ≪≫
    ScalarExtensionHopfSpecR7.groupIso F L R S
      (SourceUnitaryWeightSplitCoordinatesR8.HopfPart.equiv F L d n lam hn hLang K hquad e w hw hDescent)

theorem groupIso_underlying :
    (groupIso F L d n lam hn hLang K hquad e w hw hDescent).hom.hom.hom.left=
      (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom ≫
        Spec.map (CommRingCat.ofHom
          (SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.equiv F L d n lam hn hLang K hquad e w hw hDescent).symm.toRingHom) := by
  change ((_ ≫ _) ≫ _)=(_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem groupIso_projection :
    (groupIso F L d n lam hn hLang K hquad e w hw hDescent).hom.hom.hom.left ≫
      (SpecialLinearCentralizerSchemeR6.specialGroup L J W).X.hom=
        pullback.snd (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (groupIso F L d n lam hn hLang K hquad e w hw hDescent).hom.hom.hom.w

theorem groupIso_inverse :
    GrpObj.inv (X := (pullbackGroup F L d n lam hn hLang K hquad e w).X) ≫
      (groupIso F L d n lam hn hLang K hquad e w hw hDescent).hom.hom.hom=
    (groupIso F L d n lam hn hLang K hquad e w hw hDescent).hom.hom.hom ≫
      GrpObj.inv (X := (SpecialLinearCentralizerSchemeR6.specialGroup L J W).X) :=
  GrpObj.inv_hom _

end Feit.SourceUnitaryWeightLeviPresentationR8.BaseChange

noncomputable section
open CategoryTheory Opposite
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWeightLeviPresentationR8.Inclusion
open SourceUnitarySpecialInclusionCoordinatesR7
private theorem special_coordinate_ext (K I : Type) [CommRing K]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    {A : Type} [CommRing A] [Algebra K A]
    (f g : SpecialLinearCentralizerCoordinateR6.SpecialRing K I w →ₐ[K] A)
    (hfg : SpecialLinearCentralizerCoordinateR6.toSpecial K I w f=
      SpecialLinearCentralizerCoordinateR6.toSpecial K I w g) : f=g :=
  (SpecialLinearCentralizerCoordinateR6.coordinateEquiv K I w).injective hfg

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "J" => Fin n
local notation "W" => SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam w
local notation "B₀" => SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w
local notation "R₀" => SourceUnitaryWeightSplitPointsR8.RationalRing F L d n lam hn hLang K hquad e w
local notation "R" => SourceUnitaryWeightSplitPointsR8.BaseRing F L d n lam hn hLang K hquad e w
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local notation "v" => Equiv.refl (Fin n)
local notation "h" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Rtop" => QuadraticSpecialUnitarySplitPointsR7.RationalRing (Fin n) F K hquad
local notation "j" => rationalPullback (Fin n) F K hquad B₀
local notation "EL" => SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.equiv F L d n lam hn hLang K hquad e w hw hDescent
local notation "EA" => QuadraticSpecialUnitarySplitBaseChangeR7.equiv (Fin n) J F K hquad L e v h
local notation "jL" => SpecialLinearAmbientCoordinateR6.ambientPullback L J W

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem point_inclusion (g : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad B₀ A) :
    QuadraticSpecialUnitarySplitPointsR7.pointEquiv (Fin n) J F K hquad L e v h A
      (QuadraticUnitarySubalgebraSpecialInclusionR7.pointInclusion (Fin n) F K hquad B₀ A g)=
    SpecialLinearWeightProperR6.forgetWeights J W A
      (SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent g) := by
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  rw [QuadraticSpecialUnitarySplitPointsR7.pointEquiv_toGL]
  change Units.mapEquiv (Matrix.reindexRingEquiv A (Equiv.refl (Fin n))).toMulEquiv
    ((GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) h A)⁻¹ *
      QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g.val.val *
        GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) h A)=
    SpecialLinearGroup.toGL (SourceUnitaryWeightSplitPointsR8.ambientEquiv
      F L d n lam hn hLang K hquad e A g.val)
  rw [SourceUnitaryWeightSplitPointsR8.ambientEquiv_toGL]
  apply Units.ext
  rfl

theorem restrict_tensor (f : R →ₐ[L] A) :
    QuadraticSpecialUnitarySplitPointsR7.restrict (Fin n) F K hquad L A
      (f.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j))=
    (SourceUnitaryWeightSplitPointsR8.restrict F L d n lam hn hLang K hquad e w A f).comp j := by
  ext x
  change f (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j (1 ⊗ₜ[F] x))=f (1 ⊗ₜ[F] j x)
  rw [ScalarExtensionPullbackNaturalityR7.tensorMap_right]

theorem homEquiv_inclusion (f : R →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0)
      (QuadraticSpecialUnitarySplitPointsR7.homEquiv (Fin n) J F K hquad L e v h A
        (f.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j)))=
    SpecialLinearWeightProperR6.forgetWeights J W A
      (SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent
        (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
          (SourceUnitaryWeightSplitPointsR8.restrict F L d n lam hn hLang K hquad e w A f))) := by
  rw [QuadraticSpecialUnitarySplitPointsR7.homEquiv_points,
    restrict_tensor F L d n lam hn hLang K hquad e w A f,
    rationalPullback_points,
    point_inclusion F L d n lam hn hLang K hquad e w hw hDescent A]

theorem homEquiv_square (f : S →ₐ[L] A) :
    QuadraticSpecialUnitarySplitPointsR7.homEquiv (Fin n) J F K hquad L e v h A
      ((f.comp (EL).toAlgHom).comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j))=
      f.comp jL := by
  apply special_coordinate_ext L J (fun _=>0) (A := A)
  exact (homEquiv_inclusion F L d n lam hn hLang K hquad e w hw hDescent A
    (f.comp (EL).toAlgHom)).trans
      ((congrArg (SpecialLinearWeightProperR6.forgetWeights J W A)
        (SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.points_diagram
          F L d n lam hn hLang K hquad e w hw hDescent A f)).trans
        (SpecialLinearAmbientCoordinateR6.toSpecial_ambientPullback L J W f).symm)

theorem coordinate_square :
    (EL).toAlgHom.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j)=
      (jL).comp (EA).toAlgHom := by
  apply (QuadraticSpecialUnitarySplitPointsR7.homEquiv (Fin n) J F K hquad L e v h S).injective
  rw [QuadraticSpecialUnitarySplitBaseChangeR7.homEquiv_precompose]
  simpa only [AlgHom.id_comp] using
    homEquiv_square F L d n lam hn hLang K hquad e w hw hDescent S (AlgHom.id L S)

end Feit.SourceUnitaryWeightLeviPresentationR8.Inclusion

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWeightLeviPresentationR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6
open SourceUnitarySpecialInclusionCoordinatesR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "J" => Fin n
local notation "W" => SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam w
local notation "B₀" => SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w
local notation "R₀" => SourceUnitaryWeightSplitPointsR8.RationalRing F L d n lam hn hLang K hquad e w
local notation "R" => SourceUnitaryWeightSplitPointsR8.BaseRing F L d n lam hn hLang K hquad e w
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local notation "v" => Equiv.refl (Fin n)
local notation "h" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Rtop" => QuadraticSpecialUnitarySplitPointsR7.RationalRing (Fin n) F K hquad
local notation "j" => rationalPullback (Fin n) F K hquad B₀
local notation "EL" => SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.equiv F L d n lam hn hLang K hquad e w hw hDescent
local notation "EA" => QuadraticSpecialUnitarySplitBaseChangeR7.equiv (Fin n) J F K hquad L e v h
local notation "jL" => SpecialLinearAmbientCoordinateR6.ambientPullback L J W

local notation "lowerE" => SourceUnitaryWeightLeviPresentationR8.BaseChange.groupIso F L d n lam hn hLang K hquad e w hw hDescent
local notation "ambientE" => QuadraticSpecialUnitarySplitGroupR7.groupIso (Fin n) J F K hquad L e v h

local instance targetCommRing (w' : J → ℤ) : CommRing
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J w') :=
  SpecialLinearAmbientCoordinateR6.specialCommRing L J w'
local instance targetAlgebra (w' : J → ℤ) : Algebra L
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J w') :=
  SpecialLinearAmbientCoordinateR6.specialAlgebra L J w'

private theorem scalarExtension_map_hom
    (H G : Grp (Over (Spec (CommRingCat.of F)))) (f : H ⟶ G) :
    ((ClassicalSpecialLinearLeviPresentationR7.scalarExtension F L).map f).hom.hom=
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map f.hom.hom := rfl

private theorem ambient_comparison : (ambientE).hom.hom.hom=
    (ScalarExtensionPullbackNaturalityR7.overIso F L Rtop).hom ≫
      ScalarExtensionPullbackNaturalityR7.overMap L _ _ (EA).symm.toAlgHom := by
  apply Over.OverMorphism.ext
  rw [QuadraticSpecialUnitarySplitGroupR7.groupIso_underlying]
  change (_ ≫ _ ≫ _)=((_ ≫ _) ≫ _)
  exact (Category.assoc _ _ _).symm

private theorem lower_comparison : (lowerE).hom.hom.hom=
    (ScalarExtensionPullbackNaturalityR7.overIso F L R₀).hom ≫
      ScalarExtensionPullbackNaturalityR7.overMap L _ _ (EL).symm.toAlgHom := by
  apply Over.OverMorphism.ext
  rw [SourceUnitaryWeightLeviPresentationR8.BaseChange.groupIso_underlying]
  change (_ ≫ _ ≫ _)=((_ ≫ _) ≫ _)
  exact (Category.assoc _ _ _).symm

private theorem rational_comparison :
    (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B₀).hom.hom=
      ScalarExtensionPullbackNaturalityR7.overMap F Rtop R₀ j := rfl

private theorem model_comparison :
    (SpecialLinearAmbientSchemeR6.ambientInclusion L J W).hom.hom=
      ScalarExtensionPullbackNaturalityR7.overMap L _ _ jL := rfl

private theorem comparison_square :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map
      (ScalarExtensionPullbackNaturalityR7.overMap F Rtop R₀ j) ≫
        (ScalarExtensionPullbackNaturalityR7.overIso F L Rtop).hom ≫
          ScalarExtensionPullbackNaturalityR7.overMap L
            (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)) (L ⊗[F] Rtop) (EA).symm.toAlgHom=
    (ScalarExtensionPullbackNaturalityR7.overIso F L R₀).hom ≫
      ScalarExtensionPullbackNaturalityR7.overMap L
        (SpecialLinearCentralizerCoordinateR6.SpecialRing L J W) (L ⊗[F] R₀) (EL).symm.toAlgHom ≫
        ScalarExtensionPullbackNaturalityR7.overMap L
          (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0))
          (SpecialLinearCentralizerCoordinateR6.SpecialRing L J W) jL := by
  have hs := SourceUnitaryWeightLeviPresentationR8.Inclusion.coordinate_square
    F L d n lam hn hLang K hquad e w hw hDescent
  have hc := ScalarExtensionCoordinateNaturalityR7.comparison_natural F L Rtop R₀
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0))
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J W) j EA EL jL hs
  exact hc

theorem inclusion_square :
    (ClassicalSpecialLinearLeviPresentationR7.scalarExtension F L).map
      (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B₀) ≫
        (ambientE).hom=
      (lowerE).hom ≫ SpecialLinearAmbientSchemeR6.ambientInclusion L J W := by
  apply Grp.hom_ext
  simp only [Grp.comp_hom_hom,scalarExtension_map_hom,
    rational_comparison,ambient_comparison,lower_comparison,model_comparison,Category.assoc]
  exact comparison_square F L d n lam hn hLang K hquad e w hw hDescent

def presentation (hbalanced : ∑i,w i=0) : ClassicalSpecialLinearLeviPresentationR7.Presentation F L J W
    (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀)
    (QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad)
    (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B₀) where
  positive_rank := by simpa only [Fintype.card_fin] using hn
  balanced := ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm.sum_comp w).trans hbalanced
  ambientIso := ambientE
  lowerIso := lowerE
  inclusion_square := inclusion_square F L d n lam hn hLang K hquad e w hw hDescent

def orbitPresentation : ClassicalSpecialLinearLeviPresentationR7.Presentation F L (Fin n)
    (SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam
      (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))
    (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad
      (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e
        (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam)))
    (QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad)
    (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad
      (SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e
        (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))) :=
  presentation F L d n lam hn hLang K hquad e
    (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam)
    (SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam) hDescent
    (ScalarLabelOrbitWeightsR6.sourceWeights_sum L (inverseFrobenius F L) d n lam)

/-- The very same F-group in the presentation has precisely the original
rational M, with the original finite SU inclusion. -/
def originalPointEquiv :
    ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀).X) ≃*
        SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e w :=
  SourceUnitaryLowerSpecialSchemeR7.originalPointEquiv F L d n lam hn hLang K hquad e w

theorem original_inclusion_point
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀).X) :
    (originalPointEquiv F L d n lam hn hLang K hquad e w f).val=
      (QuadraticUnitaryOriginalEquivalenceR7.equivSU F K hquad n).symm
        (QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)
          (f ≫ (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B₀).hom.hom)) :=
  SourceUnitaryLowerSpecialSchemeR7.originalPointEquiv_inclusion F L d n lam hn hLang K hquad e w f

end Feit.SourceUnitaryWeightLeviPresentationR8

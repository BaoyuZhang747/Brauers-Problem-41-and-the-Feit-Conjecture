import Feit.SourceUnitarySpecialInclusionCoordinatesR7
import Feit.SourceUnitaryLowerSpecialGroupPullbackR7
import Feit.QuadraticSpecialUnitarySplitGroupR7
import Feit.ScalarExtensionCoordinateNaturalityR7
import Feit.ClassicalSpecialLinearLeviPresentationR7

/-! Concrete original lower-SU classical block presentation. Both ambient
and lower categorical group isomorphisms retain the same quadratic embedding,
source multiplicity index and Lang matrix. The inclusion square is proved
from its actual coordinate maps, not assumed. Ordered parabolic descent and
an abstract unipotent-radical predicate are not asserted here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySpecialLeviPresentationR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7
open SourceUnitarySpecialInclusionCoordinatesR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "J" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "B₀" => rationalAlgebra F L d n lam hn hLang K e z hgraph
local notation "R₀" => SourceUnitaryLowerSpecialPointsR7.RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "R" => SourceUnitaryLowerSpecialPointsR7.BaseRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local notation "v" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "h" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Rtop" => QuadraticSpecialUnitarySplitPointsR7.RationalRing (Fin n) F K hquad
local notation "j" => rationalPullback (Fin n) F K hquad B₀
local notation "EL" => SourceUnitaryLowerSpecialBaseChangeR7.equiv F L d n lam hn hLang K hquad e z hgraph hDescent
local notation "EA" => QuadraticSpecialUnitarySplitBaseChangeR7.equiv (Fin n) J F K hquad L e v h
local notation "jL" => SpecialLinearAmbientCoordinateR6.ambientPullback L J W

local notation "lowerE" => SourceUnitaryLowerSpecialGroupPullbackR7.groupIso F L d n lam hn hLang K hquad e z hgraph hDescent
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
  rw [SourceUnitaryLowerSpecialGroupPullbackR7.groupIso_underlying]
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
  have hs := SourceUnitarySpecialInclusionCoordinatesR7.coordinate_square
    F L d n lam hn hLang K hquad e z hgraph hDescent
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
  exact comparison_square F L d n lam hn hLang K hquad e z hgraph hDescent

def presentation : ClassicalSpecialLinearLeviPresentationR7.Presentation F L J W
    (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀)
    (QuadraticSpecialUnitaryAffineR7.group (Fin n) F K hquad)
    (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B₀) where
  positive_rank := by rw [index_card]; exact hn
  balanced := ScalarLabelAllGraphWeightsR6.sourceWeights_sum L (inverseFrobenius F L) d n lam z.val hgraph
  ambientIso := ambientE
  lowerIso := lowerE
  inclusion_square := inclusion_square F L d n lam hn hLang K hquad e z hgraph hDescent

end Feit.SourceUnitarySpecialLeviPresentationR7

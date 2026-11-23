import Feit.ConjugateWeightSpecialInclusionR8
import Feit.ConjugateWeightGroupPullbackR7
import Feit.SpecialLinearSplitGroupR7
import Feit.ScalarExtensionCoordinateNaturalityR7
import Feit.ClassicalSpecialLinearLeviPresentationR7

/-! The actual rational determinant-one subgroup has the independent classical
block presentation. The lower and ambient maps retain the SAME conjugator;
their categorical inclusion square is derived from the actual coordinates. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateWeightSpecialPresentationR8
open Matrix ConjugateWeightRationalAlgebraR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
variable (F L I : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)
local notation "B₀" => rationalAlgebra L I w h F
local notation "R₀" => ConjugateWeightSpecialPointsR7.RationalRing F L I w h
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L I w
local instance targetCommRing (w' : I → ℤ) : CommRing
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w') :=
  SpecialLinearAmbientCoordinateR6.specialCommRing L I w'
local instance targetAlgebra (w' : I → ℤ) : Algebra L
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w') :=
  SpecialLinearAmbientCoordinateR6.specialAlgebra L I w'
local notation "Rtop" => SpecialLinearSplitPointsR7.RationalRing I F
local notation "j" => MatrixSubalgebraSpecialAmbientCoordinateR7.ambientPullback F I B₀
local notation "EL" => ConjugateWeightSpecialBaseChangeR7.equiv F L I w h e he hh hDescent
local notation "EA" => SpecialLinearSplitBaseChangeR7.equiv I I F L (Equiv.refl I) h
local notation "jL" => SpecialLinearAmbientCoordinateR6.ambientPullback L I w
local notation "lowerE" => ConjugateWeightGroupPullbackR7.specialIso F L I w h e he hh hDescent
local notation "ambientE" => SpecialLinearSplitGroupR7.groupIso I I F L (Equiv.refl I) h

private theorem scalarExtension_map_hom
    (H G : Grp (Over (Spec (CommRingCat.of F)))) (f : H ⟶ G) :
    ((ClassicalSpecialLinearLeviPresentationR7.scalarExtension F L).map f).hom.hom=
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map f.hom.hom := rfl

private theorem ambient_comparison : (ambientE).hom.hom.hom=
    (ScalarExtensionPullbackNaturalityR7.overIso F L Rtop).hom ≫
      ScalarExtensionPullbackNaturalityR7.overMap L _ _ (EA).symm.toAlgHom := by
  apply Over.OverMorphism.ext
  rw [SpecialLinearSplitGroupR7.groupIso_underlying]
  change (_ ≫ _ ≫ _)=((_ ≫ _) ≫ _)
  exact (Category.assoc _ _ _).symm

private theorem lower_comparison : (lowerE).hom.hom.hom=
    (ScalarExtensionPullbackNaturalityR7.overIso F L R₀).hom ≫
      ScalarExtensionPullbackNaturalityR7.overMap L _ _ (EL).symm.toAlgHom := by
  apply Over.OverMorphism.ext
  rw [ConjugateWeightGroupPullbackR7.specialIso_underlying,
    ConjugateWeightSchemeBaseChangeR7.specialIso_underlying]
  change (_ ≫ _ ≫ _)=((_ ≫ _) ≫ _)
  exact (Category.assoc _ _ _).symm

private theorem rational_comparison :
    (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F I B₀).hom.hom=
      ScalarExtensionPullbackNaturalityR7.overMap F Rtop R₀ j := rfl

private theorem model_comparison :
    (SpecialLinearAmbientSchemeR6.ambientInclusion L I w).hom.hom=
      ScalarExtensionPullbackNaturalityR7.overMap L _ _ jL := rfl

private theorem comparison_square :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map
      (ScalarExtensionPullbackNaturalityR7.overMap F Rtop R₀ j) ≫
        (ScalarExtensionPullbackNaturalityR7.overIso F L Rtop).hom ≫
          ScalarExtensionPullbackNaturalityR7.overMap L
            (SpecialLinearCentralizerCoordinateR6.SpecialRing L I (fun _=>0)) (L ⊗[F] Rtop) (EA).symm.toAlgHom=
    (ScalarExtensionPullbackNaturalityR7.overIso F L R₀).hom ≫
      ScalarExtensionPullbackNaturalityR7.overMap L S (L ⊗[F] R₀) (EL).symm.toAlgHom ≫
        ScalarExtensionPullbackNaturalityR7.overMap L
          (SpecialLinearCentralizerCoordinateR6.SpecialRing L I (fun _=>0)) S jL := by
  have hs := ConjugateWeightSpecialInclusionR8.coordinate_square F L I w h e he hh hDescent
  have hc := ScalarExtensionCoordinateNaturalityR7.comparison_natural F L Rtop R₀
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I (fun _=>0)) S j EA EL jL hs
  exact hc

theorem inclusion_square :
    (ClassicalSpecialLinearLeviPresentationR7.scalarExtension F L).map
      (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F I B₀) ≫ (ambientE).hom=
    (lowerE).hom ≫ SpecialLinearAmbientSchemeR6.ambientInclusion L I w := by
  apply Grp.hom_ext
  simp only [Grp.comp_hom_hom,scalarExtension_map_hom,
    rational_comparison,ambient_comparison,lower_comparison,model_comparison,Category.assoc]
  exact comparison_square F L I w h e he hh hDescent

def presentation (hpos : 0<Fintype.card I) (hbalanced : ∑i,w i=0) :
    ClassicalSpecialLinearLeviPresentationR7.Presentation F L I w
      (MatrixSubalgebraSpecialSchemeR7.specialGroup F I B₀)
      (SpecialLinearCentralizerSchemeR6.specialGroup F I (fun _=>0))
      (MatrixSubalgebraSpecialAmbientSchemeR7.ambientInclusion F I B₀) where
  positive_rank := hpos
  balanced := hbalanced
  ambientIso := ambientE
  lowerIso := lowerE
  inclusion_square := inclusion_square F L I w h e he hh hDescent

end Feit.ConjugateWeightSpecialPresentationR8

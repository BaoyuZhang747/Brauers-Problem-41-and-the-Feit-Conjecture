import Feit.SourceLinearGraphGeometryR6

/-! Literal original-source matrix and point containment for the graph scalar
derived from the ORIGINAL fixed constituent. These conclusions retain the same
scalar-label matrix and all-pair cocharacter. Full projective-centralizer points
are original L-valued matrices extended constantly; no disconnected-algebra
projective-centralizer functor or rational descent is asserted. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearGraphSourceComparisonR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6 SourceLinearGraphGeometryR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open IntegerWeightSchemeCocharacterR6 FullProjectiveCentralizerR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
  (gGamma : (Matrix (Fin n) (Fin n) F)ˣ)
  (hfixGamma : Irr.automorphism
    (LinearMatrixConjugationR3.specialLinear gGamma*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi)


local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _


theorem graph_source_matrix :
    GeneralLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha)=
      GeneralLinearGroup.scalar (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)⁻¹*matrix L (scalarFrobenius F L) (commonLevel n) n alpha :=
  ScalarLabelGraphPermutationR6.corrected_source_matrix L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem fullCentralizer_GL_factors (g : fullCentralizer L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    ∃ q : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X,
      q ≫ (GeneralLinearCentralizerSchemeR6.inclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom=
        (GeneralLinearAffineGroupR6.pointEquiv L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (CommAlgCat.of L L)).symm g.val :=
  ScalarLabelAllGraphSchemeR6.fullCentralizer_factors L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g

theorem fullCentralizer_SL_factors (s : SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L)
    (hs : SpecialLinearGroup.toGL s∈fullCentralizer L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    ∃ q : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
      (specialGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X,
      q ≫ (ambientInclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom=
        (ambientPointEquiv L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (CommAlgCat.of L L)).symm s :=
  ScalarLabelAllGraphSpecialSchemeR6.fullCentralizer_factors L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) s hs

theorem fullCentralizer_SL_all_base_changes (s : SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L)
    (hs : SpecialLinearGroup.toGL s∈fullCentralizer L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha))
    (B : CommAlgCat L) (e : CommAlgCat.of L L ⟶ B)
    (t : (algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X) :
    ((algSpec (CommRingCat.of L)).map e.op ≫
      (ambientPointEquiv L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (CommAlgCat.of L L)).symm s)*
      (t ≫ (cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom)=
    (t ≫ (cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom)*
      ((algSpec (CommRingCat.of L)).map e.op ≫
        (ambientPointEquiv L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (CommAlgCat.of L L)).symm s) :=
  ScalarLabelAllGraphSpecialCocharacterR6.fullCentralizer_all_base_changes
    L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) s hs B e t

end Feit.SourceLinearGraphSourceComparisonR6

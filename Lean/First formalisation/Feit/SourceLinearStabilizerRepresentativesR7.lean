import Feit.SourceLinearOriginalRecognizedActionsR7
import Feit.StandardLinearStabilizerImageR7

/-! Every class in the actual original character-stabilizer image has a
compatible finite GL/SL representative preserving the SAME source L/M.
The scalar source-point law and exact quotient class are retained.
These representatives are not claimed to fix the constituent, nor to
form a chosen homomorphic section of the quotient. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearStabilizerRepresentativesR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 NormalizedLinearSourceCharacterInterfaceR6
open StandardLinearStabilizerImageR7 SourceLinearRationalCentralizerR6
open SourceLinearRationalActionsR6 MatrixGraphFrobeniusR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n)


variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

include hE2 hrho hchi hsep hGL hKL hn3 in
theorem image_representative (x : StandardLinearStabilizerImageR7.image F (Fin n) chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∃ A : MulAut (GeneralLinearGroup (Fin n) F),
      ∃ a : MulAut (SpecialLinearGroup (Fin n) F),
      projection F (Fin n) a=x.val ∧
      (∀y:SpecialLinearGroup (Fin n) F,A (SpecialLinearGroup.toGL y)=SpecialLinearGroup.toGL (a y)) ∧
      A (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
        scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*
          SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀y:GeneralLinearGroup (Fin n) F,
        A y∈rationalGL F L (commonLevel n) n alpha hn hLang ↔y∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀y:SpecialLinearGroup (Fin n) F,
        a y∈rationalSL F L (commonLevel n) n alpha hn hLang ↔y∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨g,tau,hcase⟩ := StandardLinearStabilizerImageR7.image_representative F (Fin n) p hKL
    (by simpa only [Fintype.card_fin] using hn3) chi x
  rcases hcase with ⟨hfix,hproj⟩ | ⟨hfix,hproj⟩
  · obtain ⟨z,t,hpoint,hL,hM⟩ := SourceLinearOriginalRecognizedActionsR7.coefficients_word
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang g tau hfix
    refine ⟨z,MulAut.conj t*coefficients tau,
      LinearMatrixConjugationR3.specialLinear t*LinearCoefficientAutomorphismsR3.specialLinear tau,
      ?_,?_,hpoint,hL,hM⟩
    · rw [map_mul,conjugation_projection,one_mul]
      exact hproj
    · intro y
      change t*coefficients tau (SpecialLinearGroup.toGL y)*t⁻¹=
        SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear t
          (LinearCoefficientAutomorphismsR3.specialLinear tau y))
      rw [LinearMatrixConjugationR3.toGL_specialLinear,←StandardLinearOuterFactorsR7.coefficients_square]
  · obtain ⟨z,t,hpoint,hL,hM⟩ := SourceLinearOriginalRecognizedActionsR7.inverse_field_word
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang g tau hfix
    refine ⟨z,MulAut.conj t*(inverseTranspose*coefficients tau),
      LinearMatrixConjugationR3.specialLinear t*
        (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau),
      ?_,?_,hpoint,hL,hM⟩
    · rw [map_mul,conjugation_projection,one_mul]
      exact hproj
    · intro y
      change t*inverseTranspose (coefficients tau (SpecialLinearGroup.toGL y))*t⁻¹=
        SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear t
          (StandardLinearAutomorphismsR3.graph F (Fin n) (LinearCoefficientAutomorphismsR3.specialLinear tau y)))
      rw [LinearMatrixConjugationR3.toGL_specialLinear,StandardLinearAutomorphismsR3.toGL_graph,
        ←StandardLinearOuterFactorsR7.coefficients_square]

include hE2 hrho hchi hsep hGL hKL hn3 in
theorem image_le_preserving_image :
    StandardLinearStabilizerImageR7.image F (Fin n) chi ≤
      (BKNT.subgroupAutomorphisms (rationalSL F L (commonLevel n) n alpha hn hLang)).map
        (projection F (Fin n)) := by
  intro x hx
  obtain ⟨z,A,a,hproj,hsquare,hpoint,hL,hM⟩ := image_representative
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 hLang ⟨x,hx⟩
  exact ⟨a,hM,hproj⟩

end Feit.SourceLinearStabilizerRepresentativesR7

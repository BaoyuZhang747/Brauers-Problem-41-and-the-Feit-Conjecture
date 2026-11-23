import Feit.SourceLinearOriginalRecognizedActionsR7
import Feit.FinitePrimeWordEmbeddingR7
import Feit.SourceConjugateSpecialCorrectionR7
import Feit.MatrixGraphFrobeniusRootsR6

/-! Original published rho and its actual fixed SL constituent provide the
literal scalar stabilization needed by norm adjustment for the original prime
word. The correction is made determinant one by an explicit SAME-h diagonal
source centralizer element. No scalar-stabilization or weight premise remains;
rationality of this intermediate SL(L) correction is not asserted. -/
noncomputable section
open scoped Classical
namespace Feit.SourceLinearPrimeScalarR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusCharacterFourierR3 NormalizedLinearSourceCharacterInterfaceR6
open MatrixGraphFrobeniusR3 StandardUnitaryMatrixActionsR7 FiniteFieldFixedMatricesR3
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open SourceConjugateCentralizerLangR7.Linear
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

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)


local notation "H" => SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang
local notation "S" => ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha
local notation "SP" => SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang

include hE2 hrho hchi hsep hGL in
theorem prime_word (k : ℕ) (b : Bool) (g : GeneralLinearGroup (Fin n) F)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
      (if b then StandardLinearAutomorphismsR3.graph F (Fin n)*
        LinearCoefficientAutomorphismsR3.specialLinear (FinitePrimeWordEmbeddingR7.primeField F L p k)
       else LinearCoefficientAutomorphismsR3.specialLinear (FinitePrimeWordEmbeddingR7.primeField F L p k))) chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
    ∃ y : SpecialLinearGroup (Fin n) L,
      (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p (if b then 1 else 0) k)
        (coordinate F L (commonLevel n) n alpha H S)=
          GeneralLinearGroup.scalar _ z.val⁻¹*coordinate F L (commonLevel n) n alpha H S := by
  have hpoint : ∃ z : fixedTorus (scalarFrobenius F L) 1,∃t:GeneralLinearGroup (Fin n) F,
      (MulAut.conj t*matrixAction F (I:=Fin n) (FinitePrimeWordEmbeddingR7.primeField F L p k) b) SP=
        SourceLinearRationalActionsR6.scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*SP := by
    cases b
    · obtain ⟨z,t,hp,_,_⟩ := SourceLinearOriginalRecognizedActionsR7.coefficients_word
        h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang
        g (FinitePrimeWordEmbeddingR7.primeField F L p k) hfix
      exact ⟨z,t,hp⟩
    · obtain ⟨z,t,hp,_,_⟩ := SourceLinearOriginalRecognizedActionsR7.inverse_field_word
        h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang
        g (FinitePrimeWordEmbeddingR7.primeField F L p k) hfix
      exact ⟨z,t,hp⟩
  obtain ⟨z,t,hpoint⟩ := hpoint
  have hp := FinitePrimeWordEmbeddingR7.scalar_stabilization F L p n k b SP t
    (SourceLinearRationalActionsR6.scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹) z.val⁻¹
    (SourceLinearRationalActionsR6.scalarPoint_embedding F L (commonLevel n) n alpha hn hLang z⁻¹) hpoint
  have hcoord : unitEmbedding (algebraMap F L) SP=coordinate F L (commonLevel n) n alpha H S :=
    SourceLinearLangChoiceR6.sourcePoint_embedding F L (commonLevel n) n alpha hn hLang
  rw [hcoord] at hp
  obtain ⟨i₀,y,hy,hpoint⟩ := SourceConjugateSpecialCorrectionR7.Linear.special_correction
    F L (commonLevel n) n alpha hn H (matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) b)
    (unitEmbedding (algebraMap F L) t) z.val⁻¹ hp
  refine ⟨z,y,?_⟩
  have heq : matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) b=
      linearRoot (Fin n) L p (if b then 1 else 0) k := by
    cases b <;> simp [matrixAction,linearRoot,coefficientFrobenius]
  rwa [heq] at hpoint
end Feit.SourceLinearPrimeScalarR7

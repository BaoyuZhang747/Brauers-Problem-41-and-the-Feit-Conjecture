import Feit.MatrixFrobeniusFiniteFieldR6
import Feit.SourceLinearPrimeScalarR7
import Feit.StandardLinearNoGraphArithmeticR7

/-! The ACTUAL no-pure-graph stabilizer image determines the normalized
prime root and SAME-source determinant-one scalar stabilization. Cyclicity,
parity, divisor arithmetic, the generator, and root power are derived. -/
noncomputable section
open scoped Classical
namespace Feit.SourceLinearNoGraphRootR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusCharacterFourierR3 NormalizedLinearSourceCharacterInterfaceR6
open MatrixGraphFrobeniusR3 StandardUnitaryMatrixActionsR7 FiniteFieldFixedMatricesR3
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusFiniteFieldR6 FiniteClassicalLangStatementR6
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

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

include hE2 hrho hchi hsep hGL hKL hPerfect hSimple in
theorem original_root (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (hno : StandardLinearStabilizerImageR7.projection F (Fin n)
      (StandardLinearAutomorphismsR3.graph F (Fin n))∉StandardLinearStabilizerImageR7.image F (Fin n) chi) :
    let r := Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)
    let k := f/r
    IsCyclic (StandardLinearStabilizerImageR7.image F (Fin n) chi) ∧ r∣f ∧ 0<k ∧ k*r=f ∧
    ∃ a : ℕ,a≤1 ∧ Even (a*r) ∧
    StandardLinearStabilizerImageR7.image F (Fin n) chi=Subgroup.zpowers
      (StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))^a*
        StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k) ∧
    (linearRoot (Fin n) L p a k)^r=linearFrobenius F L n ∧
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
    ∃ y : SpecialLinearGroup (Fin n) L,
      (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p a k)
        (coordinate F L (commonLevel n) n alpha H S)=
          GeneralLinearGroup.scalar _ z.val⁻¹*coordinate F L (commonLevel n) n alpha H S := by
  obtain ⟨hcyc,hd,hk,hkr,a,ha,hpar,hgen,g,hfix⟩ := StandardLinearNoGraphArithmeticR7.noGraph_arithmetic
    F (Fin n) p hKL (by simpa using h3) f hq chi hno
  refine ⟨hcyc,hd,hk,hkr,a,ha,hpar,hgen,?_,?_⟩
  · rw [linearRoot_power _ _ _ _ _ _ f hpar hkr,coefficient_eq_linear F L p f hq n]
  · have heq : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^(f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))).toRingEquiv=
        FinitePrimeWordEmbeddingR7.primeField F L p (f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) := by
      apply RingEquiv.ext
      intro x
      change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^_) x=_
      rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,
        FinitePrimeWordEmbeddingR7.primeField_apply]
    rw [StandardLinearNoGraphArithmeticR7.primeWord_pow F (Fin n) p,heq] at hfix
    have hac : a=0 ∨ a=1 := by omega
    rcases hac with rfl | rfl
    · simpa using
        SourceLinearPrimeScalarR7.prime_word h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang
          _ false g (by simpa using hfix)
    · simpa using
        SourceLinearPrimeScalarR7.prime_word h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang
          _ true g (by simpa using hfix)
end Feit.SourceLinearNoGraphRootR7

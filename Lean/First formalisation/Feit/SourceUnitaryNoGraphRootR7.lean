import Feit.MatrixFrobeniusFiniteFieldR6
import Feit.SourceUnitaryPrimeScalarR7
import Feit.StandardUnitaryNoGraphArithmeticR7

/-! Actual no-pure-graph stabilizer image supplies the normalized root order,
prime exponent, exact Frobenius power and SAME original source scalar law.
Only old KL/source character and original Lang inputs remain. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryNoGraphRootR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryMatrixActionsR7 FiniteFieldFixedMatricesR3
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusFiniteFieldR6 FiniteClassicalLangStatementR6
open SourceConjugateCentralizerLangR7.Unitary
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
local notation "H" => SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang
local notation "HE" => SourceUnitaryLangDescentR6.solution_equation F L (commonLevel n) n alpha hn hLang
local notation "S" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "SP" => SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e


variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hE2 hrho hchi hsep hGU hKL hPerfect hSimple in
theorem original_root (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (hno : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∉
        StandardUnitaryStabilizerImageR7.image F K hquad n chi) :
    let r := Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)
    let k := f/r
    Odd r ∧ r∣f ∧ 0<k ∧ k*r=f ∧
    StandardUnitaryStabilizerImageR7.image F K hquad n chi=Subgroup.zpowers
      (SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)*
        StandardUnitaryCyclicOuterR7.frobeniusClass F K hquad n p^k) ∧
    (unitaryRoot (Fin n) L p k)^r=unitaryFrobenius F L n ∧
    ∃ z : fixedTorus (inverseFrobenius F L) 1,
    ∃ y : SpecialLinearGroup (Fin n) L,
      (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k)
        (coordinate F L (commonLevel n) n alpha H S)=
          GeneralLinearGroup.scalar _ z.val⁻¹*coordinate F L (commonLevel n) n alpha H S := by
  obtain ⟨hr,hd,hk,hkr,hgen,g,hfix⟩ := StandardUnitaryNoGraphArithmeticR7.noGraph_arithmetic
    F K hquad n p hKL h3 f hq chi hno
  refine ⟨hr,hd,hk,hkr,hgen,?_,?_⟩
  · rw [unitaryRoot_power _ _ _ _ _ f hr hkr,unitaryRoot_eq_unitary F L p f hq n]
  · rw [StandardUnitaryNoGraphArithmeticR7.primeWord_pow F K hquad n p] at hfix
    exact SourceUnitaryPrimeScalarR7.prime_word h hb hJordan hGU hsep F K L hquad e hGrove hLang
      p psi U hE2 n hn alpha rho hrho chi hchi _ g hfix
end Feit.SourceUnitaryNoGraphRootR7

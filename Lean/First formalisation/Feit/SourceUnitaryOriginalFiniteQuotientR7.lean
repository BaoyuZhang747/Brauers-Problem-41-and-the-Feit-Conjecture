import Feit.SourceUnitaryAllPairFiniteQuotientR7
import Feit.TwoStepFieldKernelR7
import Feit.MatrixPreferredFieldImageR7
import Feit.SourceUnitaryPureGraphDefectsR7
import Feit.SourceAllPairExtensionR7
import Feit.PairedSourceExtensionR7
import Feit.MatrixPreferredFieldProjectionR7
import Feit.SourceUnitaryPrimeFieldScalarR7
import Feit.SourceUnitaryPrimeScalarR7
import Feit.SourceConjugateAllPairDefectsR7
import Feit.SourceUnitaryGraphFieldStabilityR6
import Feit.StandardUnitaryGraphPresentArithmeticR7
import Feit.UnitaryPrimeWordEmbeddingR7

/-! The ORIGINAL published character and its original constituent yield the
actual finite corrected-action quotient. Both scalar source laws are derived;
the LEFT multipliers remain algebraic, while their products are recognized in
the original finite special group. The quotient is the original stabilizer field
image. Exact old Lang instances at every actual cycle field remain explicit.
No regular overgroup or character-series preservation is asserted here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryOriginalFiniteQuotientR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryGraphDatumR6 SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open IntegerWeightSchemeCocharacterR6 WeightedScalarStabilizerR6

open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n))
  (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (hgraph : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈
    StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraph)
local notation "k0" => f/r0
local notation "TAU" => UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k0

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open FiniteTorusCharacterFourierR3 CorrectedAutomorphismNormR6
open SourceConjugateCentralizerLangR7.Unitary
variable (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
local notation "H" => SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang
local notation "S" => coordinate F L (commonLevel n) n alpha H (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha)
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))


variable (hCyclesEven : ∀ (r : ℕ) (hr : 0<r), Even r →
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (hCyclesOdd : ∀ (r : ℕ) (hr : 0<r), Odd r →
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.UnitaryStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

include hE2 hrho hchi hsep hGU hKL hPerfect hSimple hgraph hq h3 hCyclesEven hCyclesOdd in
theorem original_finite_quotient :
    ∃ (gGamma : standardGU F K hquad n),
    ∃ (hfixGamma : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma*
      StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi),
    let M0 := image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H
    ∃ (b c : fixedTorus (inverseFrobenius F L) 1) (y z : SpecialLinearGroup (Fin n) L),
      (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k0) S=GeneralLinearGroup.scalar _ b.val⁻¹*S ∧
      (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c.val⁻¹*S ∧
      ∃ (l m : M0) (v w : standardSU F K hquad n),
        (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) v=l.val*SpecialLinearGroup.toGL y ∧ (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) w=m.val*SpecialLinearGroup.toGL z ∧
        ∃hN : ((FinitePairedWordGroupsR7.B00 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) M0 (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) w).subgroupOf (FinitePairedWordGroupsR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) M0 (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) v w)).Normal,
          letI := hN
          Nonempty ((FinitePairedWordGroupsR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) M0 (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) v w ⧸ (FinitePairedWordGroupsR7.B00 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) M0 (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) w).subgroupOf (FinitePairedWordGroupsR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) M0 (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) v w))≃*
            StandardUnitaryOuterFieldProjectionR7.fieldImage F K hquad n chi) := by
  obtain ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow⟩ :=
    SourceUnitaryPureGraphDefectsR7.original_defects h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi hKL h3 f hq hgraph hLang
  have hEq := SourceUnitaryLangDescentR6.solution_equation F L (commonLevel n) n alpha hn hLang
  obtain ⟨l,m,v,w,hv,hw,hN,he⟩ := SourceUnitaryAllPairFiniteQuotientR7.finite_quotient
    F L (commonLevel n) n alpha H
    (SourceUnitaryGraphDatumR6.graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (SourceUnitaryGraphDatumR6.graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    K hquad e p hKL h3 f hq chi hgraph hEq hn
    (fun o heven => hCyclesEven (WeightCycleProductCoordinatesR7.length _ _ _ _ o)
      (WeightCycleProductCoordinatesR7.length_pos _ _ _ _ o) heven)
    (fun o hodd => hCyclesOdd (WeightCycleProductCoordinatesR7.length _ _ _ _ o)
      (WeightCycleProductCoordinatesR7.length_pos _ _ _ _ o) hodd) y z b.val⁻¹ c.val⁻¹ hy hz
  exact ⟨gGamma,hfixGamma,b,c,y,z,hy,hz,l,m,v,w,hv,hw,hN,he⟩
end Feit.SourceUnitaryOriginalFiniteQuotientR7

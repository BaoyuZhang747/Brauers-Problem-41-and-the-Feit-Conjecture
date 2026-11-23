import Feit.SourceLinearAllPairFiniteQuotientR7
import Feit.TwoStepFieldKernelR7
import Feit.MatrixPreferredFieldImageR7
import Feit.SourceLinearPureGraphDefectsR7
import Feit.SourceAllPairExtensionR7
import Feit.PairedSourceExtensionR7
import Feit.MatrixPreferredFieldProjectionR7
import Feit.SourceLinearPrimeScalarR7
import Feit.SourceConjugateAllPairDefectsR7
import Feit.SourceLinearGraphFieldStabilityR6
import Feit.StandardLinearGraphPresentArithmeticR7

/-! The ORIGINAL published character and its original constituent yield the
actual finite corrected-action quotient. Both scalar source laws are derived;
the LEFT multipliers remain algebraic, while their products are recognized in
the original finite special group. The quotient is the original stabilizer field
image. Exact old Lang instances at every actual cycle field remain explicit.
No regular overgroup or character-series preservation is asserted here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
namespace Feit.SourceLinearOriginalFiniteQuotientR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6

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

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (hgraph : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈
    StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "r0" => Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ h3) chi)
local notation "k0" => f/r0
local notation "TAU" => ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k0).toRingEquiv

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _


open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open FiniteTorusCharacterFourierR3 CorrectedAutomorphismNormR6
open SourceConjugateCentralizerLangR7.Linear
variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang
local notation "S" => coordinate F L (commonLevel n) n alpha H (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha)
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))


variable (hCycles : ∀ (r : ℕ) (hr : 0<r),
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

include hE2 hrho hchi hsep hGL hKL hPerfect hSimple hgraph hq h3 hCycles in
theorem original_finite_quotient :
    ∃ (gGamma : GeneralLinearGroup (Fin n) F),
    ∃ (hfixGamma : Irr.automorphism (LinearMatrixConjugationR3.specialLinear gGamma*
      StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi),
    let M0 := image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H
    ∃ (b c : fixedTorus (scalarFrobenius F L) 1) (y z : SpecialLinearGroup (Fin n) L),
      (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k0) S=GeneralLinearGroup.scalar _ b.val⁻¹*S ∧
      (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c.val⁻¹*S ∧
      ∃ (l m : M0) (v w : SpecialLinearGroup (Fin n) F),
        (MatrixPrimeFinitePairsR7.Linear.embedding F L n) v=l.val*SpecialLinearGroup.toGL y ∧ (MatrixPrimeFinitePairsR7.Linear.embedding F L n) w=m.val*SpecialLinearGroup.toGL z ∧
        ∃hN : ((FinitePairedWordGroupsR7.B00 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) M0 (MatrixPrimeFinitePairsR7.Linear.graph F L n) w).subgroupOf (FinitePairedWordGroupsR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) M0 (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) v w)).Normal,
          letI := hN
          Nonempty ((FinitePairedWordGroupsR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) M0 (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) v w ⧸ (FinitePairedWordGroupsR7.B00 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) M0 (MatrixPrimeFinitePairsR7.Linear.graph F L n) w).subgroupOf (FinitePairedWordGroupsR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) M0 (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) v w))≃*
            StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ h3) chi) := by
  obtain ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow⟩ :=
    SourceLinearPureGraphDefectsR7.original_defects h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL h3 f hq hgraph hLang
  have hEq := SourceLinearLangChoiceR6.conjugator_spec F L (commonLevel n) n alpha hn hLang
  obtain ⟨l,m,v,w,hv,hw,hN,he⟩ := SourceLinearAllPairFiniteQuotientR7.finite_quotient
    F L (commonLevel n) n alpha H
    (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    p hKL h3 f hq chi hgraph hEq hn
    (fun o => hCycles (WeightCycleProductCoordinatesR7.length _ _ _ _ o)
      (WeightCycleProductCoordinatesR7.length_pos _ _ _ _ o)) y z b.val⁻¹ c.val⁻¹ hy hz
  exact ⟨gGamma,hfixGamma,b,c,y,z,hy,hz,l,m,v,w,hv,hw,hN,he⟩
end Feit.SourceLinearOriginalFiniteQuotientR7

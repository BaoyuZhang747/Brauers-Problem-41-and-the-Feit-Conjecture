import Feit.SourceUnitaryGraphFieldStabilityR6
import Feit.StandardUnitaryGraphPresentArithmeticR7
import Feit.UnitaryPrimeWordEmbeddingR7

/-! Actual pure-graph stabilizer membership derives both original compensating
words. The field projection's canonical prime exponent then preserves the
SAME graph-chosen all-pair GL/SL centralizer on every coefficient algebra.
Orbit commutation is derived from source multiplicities by the reused theorem;
no commuting-pair, field stability or full-orbit replacement premise is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryPureGraphFieldR7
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

include hE2 hrho hchi hsep hGU hKL hPerfect hSimple hgraph hq h3 in
theorem field_projection_stabilize : 0<k0 ∧ k0*r0=f ∧
    ∃ (gGamma : standardGU F K hquad n),
    ∃ (hfixGamma : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma*
        StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi),
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (TAU x)) ∧
    ∃ c : FiniteTorusCharacterFourierR3.fixedTorus (inverseFrobenius F L) 1, ∃ hfield : ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=
      weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
    (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha)=
      GeneralLinearGroup.scalar (Index L (inverseFrobenius F L) (commonLevel n) n alpha) c.val⁻¹*
        ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
    (∀x:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield x∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀x:SpecialLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.correctedSL L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield x∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀ (A : Type) [CommRing A] (f : A ≃+* A),
      (∀x:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A,
        WeightCentralizerSemilinearR6.reindex (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield)
          (GeneralLinearGroup.map f.toRingHom x)∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) ∧
      (∀x:SpecialLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A,
        SpecialLinearCorrectedGraphR6.reindex (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield)
          (SpecialLinearGroup.map f.toRingHom x)∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A)) := by
  obtain ⟨hcard,hd,hk,hkr,hgen,hpow,⟨g,hfix⟩,⟨gGamma,hfixGamma⟩⟩ :=
    StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic F K hquad n p hKL h3 f hq chi hgraph
  rw [StandardUnitaryNoGraphArithmeticR7.primeWord_pow] at hfix
  refine ⟨hk,hkr,gGamma,hfixGamma,?_⟩
  exact SourceUnitaryGraphFieldStabilityR6.coefficients_stabilize
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma g TAU hfix

end Feit.SourceUnitaryPureGraphFieldR7

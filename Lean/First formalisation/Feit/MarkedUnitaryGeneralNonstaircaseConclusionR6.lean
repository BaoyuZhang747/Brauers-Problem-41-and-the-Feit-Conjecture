import Feit.MarkedUnitaryNonstaircaseConclusionR6
import Feit.MarkedUnitaryMixedHCSourceR6

/-! The original-rank SU conclusion for an actual nonstaircase scalar label.
The occurring upper diagram and its removable domino are selected internally.
The literal all-determinant-twist HC pairing is derived from the registered
universal pure and mixed HC inputs through the genuine marked coefficient and
original character/quotient coordinates. Neither a pairing value nor a
character/coordinate comparison is supplied here. The middle rank is arbitrary,
including zero. One SAME beta has the original proper parabolic, exact field,
literal Levi inflation and full automorphism-stabilizer matched realization.
This remains conditional on the exact old published inputs; no geometric-rho
identification or complete manuscript proposition is asserted by this module. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryGeneralNonstaircaseConclusionR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDeterminantR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitarySourceCoordinatesR6 MarkedUnitarySourceLeviR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi
    h hb ht hJordan hGL hGU)
  (hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad e p psi
    h hb ht hJordan hGL hGU)
  (n : ℕ) (lam : UnitaryScalarLabels F L n)
  (hnon : ∃o,∀a,lam.val o≠StaircaseYoungDiagramsR2.staircase a)

local notation "Lambda" => MarkedNonstaircaseChoiceR6.upper
  L (inverseFrobenius F L) (commonLevel n) n lam hnon
local notation "mu" => MarkedNonstaircaseChoiceR6.lower
  L (inverseFrobenius F L) (commonLevel n) n lam hnon
local notation "hdom" => MarkedNonstaircaseChoiceR6.domino
  L (inverseFrobenius F L) (commonLevel n) n lam hnon
local notation "hocc" => MarkedNonstaircaseChoiceR6.occurs
  L (inverseFrobenius F L) (commonLevel n) n lam hnon

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom

local instance finiteGU (d : ℕ) : Finite (standardGU F K hquad d) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU (d : ℕ) : Finite (standardSU F K hquad d) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi (a b : ℕ) : Finite (unitaryLevi F K hquad a b) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "htwist" => MarkedUnitaryMixedHCSourceR6.quotient_pairing
  F K L hquad e p psi h hb ht hpieri hmn hJordan hGL hGU hsepGU hPure hMixed
  n Lambda mu lam hdom hocc

local notation "balance" => (rank_balance L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam hdom).symm
local notation "rhoN" => unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)

variable (chi : Irr (standardSU F K hquad n))
  (hchi : Irr.LiesAbove (toGU F K hquad n) chi
    (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)))

local notation "chiB" => VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad l v n balance) chi
local notation "hchiB" => (constituent_pullback F K hquad l v n balance rhoN chi).mpr hchi
local notation "etaB" => MarkedUnitaryOriginalSelectorR6.etaOriginal
  h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chiB hchiB

def betaSource : Irr (sourceParabolic F K hquad l v n balance) :=
  MarkedUnitaryNonstaircaseConclusionR6.betaSource h hb hJordan hGL hGU hsepGL hsepGU
    F K L hquad e p psi n lam hnon htwist chi hchi

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (hn : 3≤n) (hq : n=3 → 2<Nat.card F)

include hKL hClassical hn hq in
theorem general_nonstaircase_conclusion
    (hG : BrauerRealisationInput (standardGU F K hquad (2*l+v)))
    (hP : BrauerRealisationInput (standardParabolic F K hquad l v))
    (hN : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))
    (hC : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.parabolicSpecial F K hquad l v))
    (hL : BrauerRealisationInput (MarkedUnitaryLeviFactorsR6.unitaryLevi F K hquad l v)) :
    letI : Group.IsPerfect (standardSU F K hquad (2*l+v)) :=
      (classical_structure F K hquad l v n balance hClassical hn hq).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v)) :=
      (classical_structure F K hquad l v n balance hClassical hn hq).2
    ∀ (hOmega : BrauerRealisationInput (MarkedUnitaryOriginalSelectorR6.cover chiB))
      (hLower : BrauerRealisationInput (MarkedUnitaryOriginalSelectorR6.coverLower chiB
        (standardSpecialParabolic F K hquad l v) etaB)),
      sourceParabolic F K hquad l v n balance<⊤ ∧
      Subgroup.center (standardSU F K hquad n)≤sourceParabolic F K hquad l v n balance ∧
      (betaSource h hb ht hpieri hmn hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi hPure hMixed n lam hnon chi hchi).field=chi.field ∧
      (∃ theta : Irr (sourceLevi F K hquad l v n balance),
        betaSource h hb ht hpieri hmn hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi hPure hMixed n lam hnon chi hchi =
          OrdinarySurjectiveInflationR6.inflate
            (MarkedUnitarySourceLeviEquivR6.leviProjection F K hquad l v n balance)
            (MarkedUnitarySourceLeviEquivR6.leviProjection_surjective F K hquad l v n balance) theta) ∧
      ∃ Q : CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (automorphisms chi),
        ∃ E : sourceParabolic F K hquad l v n balance ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀ u,Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
          (∀ u,Q.pair.alpha.character (E u)=
            betaSource h hb ht hpieri hmn hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi hPure hMixed n lam hnon chi hchi u) := by
  exact MarkedUnitaryNonstaircaseConclusionR6.nonstaircase_conclusion
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n
    lam hnon htwist chi hchi hKL hClassical hn hq hG hP hN hC hL

end Feit.MarkedUnitaryGeneralNonstaircaseConclusionR6

import Feit.MarkedUnitaryOriginalSelectorR6
import Feit.MarkedUnitarySourceCoordinatesR6
import Feit.MarkedUnitarySourceLeviEquivR6

/-! Actual original-rank SU conclusion with the SAME selected beta, literal
Levi inflation and full automorphism-stabilizer realization. The all-twist
HC calculation is explicitly OPEN as htwist, never a literature input.
The registered universal classical input supplies perfectness and simplicity
under the original rank and SU_3(2) exclusion. No geometric-rho claim. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryConclusionsR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDeterminantR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitarySourceCoordinatesR6 MarkedUnitarySourceLeviR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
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
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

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

variable (hocc : ∃o,lam.val o=Lambda)
  (htwist : ∀ ell : standardGU F K hquad (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+(middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)) ⧸ MarkedUnitaryStandardPacketGeometryR6.special F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam) →* ℂˣ,
    characterInnerProduct
      ((standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedUnitaryStandardPacketGeometryR6.special F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))) : standardGU F K hquad (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+(middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)) → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam))
        (fun t => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom
          (standardProjection F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam) t))) =
      if (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedUnitaryStandardPacketGeometryR6.special F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))) =
        standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom then 1 else 0)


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
  sourceCharacter F K hquad l v n balance etaB

theorem betaSource_field
    (hG : BrauerRealisationInput (standardGU F K hquad (2*l+v)))
    (hP : BrauerRealisationInput (standardParabolic F K hquad l v))
    (hN : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))
    (hC : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.parabolicSpecial F K hquad l v))
    (hL : BrauerRealisationInput (MarkedUnitaryLeviFactorsR6.unitaryLevi F K hquad l v)) :
    (betaSource h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi).field=chi.field := by
  have hf := MarkedUnitaryOriginalSelectorR6.original_field_eq
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist
    chiB hchiB hG hP hN hC hL
  exact (sourceCharacter_field F K hquad l v n balance etaB).trans
    (hf.symm.trans (VirtualCentralizer.pullbackIrr_field _ _))

theorem exists_source_inflated :
    ∃ theta : Irr (sourceLevi F K hquad l v n balance),
      betaSource h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi =
        OrdinarySurjectiveInflationR6.inflate
          (MarkedUnitarySourceLeviEquivR6.leviProjection F K hquad l v n balance)
          (MarkedUnitarySourceLeviEquivR6.leviProjection_surjective F K hquad l v n balance) theta := by
  obtain ⟨theta,htheta⟩ := MarkedUnitaryOriginalSelectorR6.exists_inflated
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chiB hchiB
  refine ⟨MarkedUnitarySourceLeviEquivR6.leviCharacter F K hquad l v n balance theta.val,?_⟩
  exact (congrArg (sourceCharacter F K hquad l v n balance) htheta).trans
    (MarkedUnitarySourceLeviEquivR6.sourceCharacter_inflation F K hquad l v n balance theta.val)

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (hn : 3≤n) (hq : n=3 → 2<Nat.card F)

include hKL hClassical hn hq in
theorem marked_conclusion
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
      (betaSource h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi).field=chi.field ∧
      (∃ theta : Irr (sourceLevi F K hquad l v n balance),
        betaSource h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi =
          OrdinarySurjectiveInflationR6.inflate
            (MarkedUnitarySourceLeviEquivR6.leviProjection F K hquad l v n balance)
            (MarkedUnitarySourceLeviEquivR6.leviProjection_surjective F K hquad l v n balance) theta) ∧
      ∃ Q : CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (automorphisms chi),
        ∃ E : sourceParabolic F K hquad l v n balance ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀ u,Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
          (∀ u,Q.pair.alpha.character (E u)=
            betaSource h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi u) := by
  letI : Group.IsPerfect (standardSU F K hquad (2*l+v)) :=
    (classical_structure F K hquad l v n balance hClassical hn hq).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v)) :=
    (classical_structure F K hquad l v n balance hClassical hn hq).2
  intro hOmega hLower
  have hnB : 3≤2*l+v := by
    have he := balance
    omega
  have hl := outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc
  refine ⟨sourceParabolic_proper F K hquad l v n balance hl,
    center_le_sourceParabolic F K hquad l v n balance hl,
    betaSource_field h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi hG hP hN hC hL,
    exists_source_inflated h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi,?_⟩
  obtain ⟨Q,E,hE,htrace⟩ := MarkedUnitaryOriginalSelectorR6.source_selector
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chiB hchiB
    hKL hnB hG hP hN hC hL hOmega hLower
  exact source_matched F K hquad l v n balance chi etaB Q E hE htrace

end Feit.MarkedUnitaryConclusionsR6

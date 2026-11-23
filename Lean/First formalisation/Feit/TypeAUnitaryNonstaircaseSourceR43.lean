import Feit.SourceUnitaryNonstaircaseConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The original unitary nonstaircase character at prescribed outer B

Reuse the retained actual published-rho identification, componentwise
transpose and marked-parabolic construction. The same constructed matched
witness supplies the prescribed-B source conclusion. The exact lower field
is derived from the native literal lower-character trace through its
surjective subgroup equivalence, then preserved under full-preimage
restriction. Universal Brauer realization is established finite-character
background; no original character comparison, field equality, selected
lower character or branch realization is an input.
-/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAUnitaryNonstaircaseSourceR43
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDeterminantR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitarySourceCoordinatesR6 MarkedUnitarySourceLeviR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
open NormalizedUnitarySourceCharacterInterfaceR6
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
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 3≤n) (alpha : UnitaryScalarLabels F L n)
  (hnonSource : ∃o,∀a,alpha.val o≠StaircaseYoungDiagramsR2.staircase a)
  (originalRho : Irr (standardGU F K hquad n))
  (hrho : originalRho=U.character n (by omega) alpha)

local notation "lam" => ScalarLabelTransposeR6.transpose
  L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "hnon" => (ScalarLabelTransposeR6.occurring_nonstaircase_iff
  L (inverseFrobenius F L) (commonLevel n) n alpha).mpr hnonSource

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
  (hchiSource : Irr.LiesAbove (toGU F K hquad n) chi originalRho)

local notation "hchi" => (SourceUnitaryCharacterIdentificationR6.original_constituent_iff
  h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n (by omega) alpha
  originalRho hrho chi).mp hchiSource

local notation "chiB" => VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad l v n balance) chi
local notation "hchiB" => (constituent_pullback F K hquad l v n balance rhoN chi).mpr hchi
local notation "etaB" => MarkedUnitaryOriginalSelectorR6.etaOriginal
  h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chiB hchiB

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (hq : n=3 → 2<Nat.card F)

include ht hpieri hmn hGL hGU hsepGL hsepGU hPure hMixed hGrove hE2 hn hnonSource hrho hchiSource hKL hClassical hq in
theorem prescribed_source_data
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (B : Subgroup (MulAut (standardSU F K hquad n) ⧸ innerAutomorphisms (standardSU F K hquad n)))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ chi.realization.automorphismStabilizer.map (outerAutomorphismMap (standardSU F K hquad n))) :
    ∃ Q : CyclotomicMatchedPairRealization (standardSU F K hquad n) chi.realization
        (B.comap (outerAutomorphismMap (standardSU F K hquad n))),
      Q.pair.alpha.field = chi.field := by
  have hnative := SourceUnitaryNonstaircaseConclusionR6.source_nonstaircase_conclusion
    h hb ht hpieri hmn hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi hPure hMixed hGrove U hE2 n hn alpha hnonSource originalRho hrho chi hchiSource hKL hClassical hq
      (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
  obtain ⟨_hproper, _hcenter, hbeta, _hinflation, P, E, _hE, htrace⟩ :=
    hnative (hBrauer _) (hBrauer _)
  have hPField : P.pair.alpha.field = chi.field := by
    change characterField P.pair.alpha.character = chi.field
    rw [← characterField_comp_eq_of_surjective P.pair.alpha.character E E.surjective]
    rw [show P.pair.alpha.character ∘ E = _ from funext htrace]
    exact hbeta
  let D := B.comap (outerAutomorphismMap (standardSU F K hquad n))
  have hD : D ≤ automorphisms chi := by
    intro b hb
    apply (Irr.automorphism_eq_self_iff b chi).mpr
    have hfixed := ((chi.realization.outer_subgroup_le_stabilizer_image_iff B).mp hB) hb
    intro x
    simpa only [Irr.realization_character] using hfixed x
  let Q := P.restrictTo D hD (TypeASourceTransportR43.inner_mem_outer_preimage B)
  have hQField : Q.pair.alpha.field = P.pair.alpha.field :=
    P.pair.restrict_alpha_field (P.fullActionPreimage D)
      (P.normal_le_fullActionPreimage D (TypeASourceTransportR43.inner_mem_outer_preimage B))
  exact ⟨Q, hQField.trans hPField⟩

end Feit.TypeAUnitaryNonstaircaseSourceR43

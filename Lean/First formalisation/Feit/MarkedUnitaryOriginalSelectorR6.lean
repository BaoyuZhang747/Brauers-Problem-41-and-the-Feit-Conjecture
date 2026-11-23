import Feit.MarkedUnitaryCanonicalSelectorR6
import Feit.MarkedUnitaryFullPacketFactorR6
import Feit.MarkedUnitaryKernelInflationR6
import Feit.SelfNormalizingSourceSelectorR6

/-! The actual marked SU selector is constructed on the original standard
special parabolic, with its literal Levi inflation witness. Selection,
field equality and the full stabilizer supplement are derived. The actual
all-determinant-twist HC calculation remains explicitly OPEN as htwist;
it is not promoted to a published input. All original psi/e data persist. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryOriginalSelectorR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryDomainReturnsR6
open MarkedUnitaryStandardPacketGeometryR6 MarkedUnitaryKernelCoordinatesR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open DeterminantRestrictionCountsR4 OrdinaryIntersectionPacketCovarianceR6
open SelectorStabilizerGeometryR2

section CoverNames
variable {G : Type} [Group G] [Finite G] [Group.IsPerfect G] (chi : Irr G)
local instance : Nonempty (Fin chi.realization.dimension) := ⟨⟨0,chi.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible
abbrev cover := SourceSelectorCoverR2.Cover chi chi.realization.representation
  (fun g => congrFun chi.realization_character g)
abbrev coverLower (U : Subgroup G) (eta : Irr U) :=
  SourceSelectorCoverR2.lower chi chi.realization.representation
    (fun g => congrFun chi.realization_character g) U eta
end CoverNames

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

local notation "delta" => StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v)
local notation "j" => toGU F K hquad (2*l+v)
local notation "hj" => inclusion_injective F K hquad l v
local notation "hk" => StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)

def kernelPacket (chi : Irr (standardSU F K hquad (2*l+v)))
    (hchi : Irr.LiesAbove j chi rho) : Packet (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) rho :=
  kernelConstituentsEquiv delta j hj hk rho ⟨chi,hchi⟩

variable (chi : Irr (standardSU F K hquad
    (2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
      middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
  (hchi : Irr.LiesAbove (toGU F K hquad
    (2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
      middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)) chi
    (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom))

local notation "kp" => kernelPacket h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom chi hchi
local notation "sel" => MarkedUnitaryCanonicalSelectorR6.selectedKernel
  h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist kp
local notation "S" => packetSet (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v)
  (leviSpecial F K hquad l v) (lowerProjection F K hquad l v)
  (lowerProjection_surjective F K hquad l v) Psi

def etaOriginal : Irr (standardSpecialParabolic F K hquad l v) :=
  originalLowerCharacter F K hquad l v sel

theorem original_pairing_one :
    characterInnerProduct
      (etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi :
        standardSpecialParabolic F K hquad l v → ℂ) (fun u => chi u.val)=1 := by
  exact (MarkedUnitaryKernelCoordinatesR6.original_pairing F K hquad l v chi sel).trans
    (MarkedUnitaryCanonicalSelectorR6.selectedKernel_pairing_one
      h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist kp)

theorem original_field_eq
    (hG : BrauerRealisationInput (standardGU F K hquad (2*l+v)))
    (hP : BrauerRealisationInput (standardParabolic F K hquad l v))
    (hN : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))
    (hC : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.parabolicSpecial F K hquad l v))
    (hL : BrauerRealisationInput (unitaryLevi F K hquad l v)) :
    chi.field=(etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi).field := by
  have hkfield : (kp).val.field=chi.field := VirtualCentralizer.pullbackIrr_field _ _
  have hsel := MarkedUnitaryCanonicalSelectorR6.selectedKernel_field_eq
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist
    hG hP hN hC hL kp
  exact hkfield.symm.trans (hsel.trans (originalLowerCharacter_field F K hquad l v sel).symm)

theorem exists_inflated :
    ∃ theta : Packet (leviSpecial F K hquad l v) Psi,
      etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi =
        MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v theta.val := by
  obtain ⟨theta,htheta⟩ := MarkedUnitaryCanonicalSelectorR6.selectedKernel_mem
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist kp
  exact ⟨theta,(congrArg (originalLowerCharacter F K hquad l v) htheta.symm).trans
    (MarkedUnitaryKernelInflationR6.original_inflated F K hquad l v theta.val)⟩

theorem exists_inflated_values :
    ∃ theta : Packet (leviSpecial F K hquad l v) Psi,
      etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi =
        MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v theta.val ∧
      ∀ u : standardSpecialParabolic F K hquad l v,
        etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi u =
          theta.val (MarkedUnitaryStandardInflationPacketsR6.lowerProjection F K hquad l v
            (MarkedUnitaryOriginalPacketR6.originalEquiv F K hquad l v u)) := by
  obtain ⟨theta,he⟩ := exists_inflated h hb hJordan hGL hGU hsepGL hsepGU
    F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi
  exact ⟨theta,he,fun u => (congrArg (fun f : Irr (standardSpecialParabolic F K hquad l v) => f u) he).trans
    (MarkedUnitaryOriginalPacketR6.originalInflated_apply F K hquad l v theta.val u)⟩

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad
    (2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
      middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam))]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad
    (2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
      middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam))]
  (hn : 3 ≤ 2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
    middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)

include hKL hn hPerfect hSimple in
theorem full_innerProduct :
    SelectorAutomorphismGeometryR2.InnerProduct (automorphisms chi)
      (lowerAutomorphisms chi (standardSpecialParabolic F K hquad l v)
        (etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi)) := by
  letI : Group.IsPerfect (standardSU F K hquad (2*l+v)) := hPerfect
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v)) := hSimple
  apply PacketSelectorChosenFactorR6.full_innerProduct (standardSpecialParabolic F K hquad l v) chi
    (etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi)
    (originalLowerCharacter F K hquad l v '' S)
  · exact original_pairing_one h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi
  · intro eta heta hone
    obtain ⟨beta,hbeta,rfl⟩ := heta
    apply congrArg (originalLowerCharacter F K hquad l v)
    apply MarkedUnitaryCanonicalSelectorR6.selectedKernel_unique
      h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist kp beta hbeta
    exact (MarkedUnitaryKernelCoordinatesR6.original_pairing F K hquad l v chi beta).symm.trans hone
  · intro a
    obtain ⟨theta,he⟩ := exists_inflated h hb hJordan hGL hGU hsepGL hsepGU
      F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi
    obtain ⟨x,b,hab,beta,hbeta⟩ := MarkedUnitaryFullPacketFactorR6.full_original_packet_factor
      h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hKL
      (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc) hn chi hchi theta a
    refine ⟨x,b,hab,?_⟩
    refine ⟨inflatedCharacter (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v)
      (leviSpecial F K hquad l v) (lowerProjection F K hquad l v)
      (lowerProjection_surjective F K hquad l v) beta.val,⟨beta,rfl⟩,?_⟩
    exact (MarkedUnitaryKernelInflationR6.original_inflated F K hquad l v beta.val).trans
      (hbeta.symm.trans (congrArg (Irr.automorphism
        (restrictionHom (standardSpecialParabolic F K hquad l v) b)) he.symm))

local instance : Nonempty (Fin chi.realization.dimension) := ⟨⟨0,chi.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible

include hKL hn hPerfect hSimple in
theorem source_selector
    (hG : BrauerRealisationInput (standardGU F K hquad (2*l+v)))
    (hP : BrauerRealisationInput (standardParabolic F K hquad l v))
    (hN : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))
    (hC : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.parabolicSpecial F K hquad l v))
    (hL : BrauerRealisationInput (unitaryLevi F K hquad l v))
    (hOmega : BrauerRealisationInput (cover chi))
    (hLower : BrauerRealisationInput (coverLower chi (standardSpecialParabolic F K hquad l v)
      (etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi))) :
    ∃ Q : CyclotomicMatchedPairRealization (standardSU F K hquad (2*l+v))
        chi.realization (automorphisms chi),
      ∃ E : standardSpecialParabolic F K hquad l v ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
        (∀ u, Q.pair.alpha.character (E u)=
          etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi u) := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Group.IsPerfect (standardSU F K hquad (2*l+v)) := hPerfect
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v)) := hSimple
  have hl := outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc
  apply SelfNormalizingSourceSelectorR6.source_selector chi chi.realization.representation
    (fun x => congrFun chi.realization_character x) (standardSpecialParabolic F K hquad l v)
    (etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi)
  · exact standardSpecialParabolic_self_normalizing F K hquad l v p hl
  · have he : chi.realization.representation.character ∘ (standardSpecialParabolic F K hquad l v).subtype =
        fun u : standardSpecialParabolic F K hquad l v => chi u.val := by
      funext u
      exact congrFun chi.realization_character u.val
    exact (congrArg (characterInnerProduct
      (etaOriginal h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi :
        standardSpecialParabolic F K hquad l v → ℂ)) he).trans
      (original_pairing_one h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi)
  · exact full_innerProduct h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi hKL hn
  · exact lt_top_iff_ne_top.mpr (standardSpecialParabolic_ne_top F K hquad l v hl)
  · exact le_of_eq (original_field_eq h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi hchi hG hP hN hC hL)
  · exact hOmega
  · exact hLower

end Feit.MarkedUnitaryOriginalSelectorR6

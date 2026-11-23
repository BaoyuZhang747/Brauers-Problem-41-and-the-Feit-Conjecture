import Feit.MarkedLinearCanonicalSelectorR6
import Feit.MarkedLinearFullPacketFactorR6
import Feit.KernelPacketSelectorPullbackR6
import Feit.MarkedLinearKernelCoordinatesR6
import Feit.SelfNormalizingSourceSelectorR6
import Feit.SourceLinearMatchedCasesR6

/-! The actual marked canonical GL character supplies an original SL
selector. The lower character is chosen by the proved kernel packet matching;
its multiplicity one and field equality are derived. The genuine original
field/graph factor theorem and packet uniqueness give the full stabilizer.
Only the original published formula/HC/structure and Brauer inputs remain;
no selected constituent, multiplicity, field comparison or factor is assumed. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearOriginalSelectorR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearLeviCharactersR6 MarkedLinearPacketReturnsR6
open MarkedLinearInflationPacketsR6 OrdinaryCyclicPacketSumR6
open DeterminantRestrictionCountsR4 OrdinaryKernelSubgroupCoordinatesR6
open OrdinaryIntersectionPacketCovarianceR6 SelectorStabilizerGeometryR2

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "delta" => (Matrix.GeneralLinearGroup.det : ambient F l v →* Fˣ)
local notation "j" => (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Index l v) F →* ambient F l v)
local notation "hk" => GeneralLinearDeterminantQuotientR3.determinant_ker F (Index l v)

def kernelPacket (chi : Irr (Matrix.SpecialLinearGroup (Index l v) F))
    (hchi : Irr.LiesAbove j chi rho) : Packet (MarkedLinearPacketMatchingR6.special F l v) rho :=
  kernelConstituentsEquiv delta j Matrix.SpecialLinearGroup.toGL_injective hk rho ⟨chi,hchi⟩

variable (hocc : ∃o,lam.val o=Lambda)
  (chi : Irr (Matrix.SpecialLinearGroup
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)) F))
  (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom))

local notation "kp" => kernelPacket h hb hJordan hGL F L p psi n Lambda mu lam hdom chi hchi
local notation "sel" => MarkedLinearCanonicalSelectorR6.selectedKernel
  h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc kp
local notation "S" => packetSet (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v)
  (MarkedLinearInflationPacketsR6.leviSpecial F l v) (specialProjection F l v)
  (specialProjection_surjective F l v) Psi

def etaOriginal : Irr (specialParabolic F l v) :=
  originalCharacter delta j Matrix.SpecialLinearGroup.toGL_injective hk (parabolic F l v) sel

theorem original_pairing_one :
    characterInnerProduct
      (etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi :
        specialParabolic F l v → ℂ) (fun u => chi u.val)=1 := by
  exact (OrdinaryKernelSubgroupCoordinatesR6.original_pairing delta j
    Matrix.SpecialLinearGroup.toGL_injective hk (parabolic F l v) chi sel).trans
    (MarkedLinearCanonicalSelectorR6.selectedKernel_pairing_one
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc kp)

theorem original_field_eq
    (hG : BrauerRealisationInput (ambient F l v))
    (hP : BrauerRealisationInput (parabolic F l v))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F l v))
    (hC : BrauerRealisationInput (parabolicSpecial F l v))
    (hL : BrauerRealisationInput (levi F l v)) :
    chi.field=(etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi).field := by
  have hkfield : (kp).val.field=chi.field := VirtualCentralizer.pullbackIrr_field _ _
  have hsel := MarkedLinearCanonicalSelectorR6.selectedKernel_field_eq
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc
    hG hP hN hC hL kp
  exact hkfield.symm.trans (hsel.trans
    (originalCharacter_field delta j Matrix.SpecialLinearGroup.toGL_injective hk (parabolic F l v) sel).symm)

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (Matrix.SpecialLinearGroup
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))]
  (hn : 3≤Fintype.card
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))

include hKL hn hPerfect hSimple in
theorem full_innerProduct :
    SelectorAutomorphismGeometryR2.InnerProduct (automorphisms chi)
      (lowerAutomorphisms chi (specialParabolic F l v)
        (etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi)) := by
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) F) := hPerfect
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index l v)) := hSimple
  apply KernelPacketSelectorPullbackR6.full_innerProduct_original delta j
    Matrix.SpecialLinearGroup.toGL_injective hk (parabolic F l v) chi sel S
  · exact MarkedLinearCanonicalSelectorR6.selectedKernel_pairing_one
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc kp
  · intro beta hbeta hpair
    exact MarkedLinearCanonicalSelectorR6.selectedKernel_unique
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc
      kp beta hbeta hpair
  · intro a
    obtain ⟨theta,htheta⟩ := MarkedLinearCanonicalSelectorR6.selectedKernel_mem
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc kp
    obtain ⟨x,b,hab,beta,hbeta⟩ := MarkedLinearFullPacketFactorR6.full_original_packet_factor
      h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom hKL
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc)
      hn chi hchi theta a
    refine ⟨x,b,hab,?_⟩
    refine ⟨inflatedCharacter (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v)
      (MarkedLinearInflationPacketsR6.leviSpecial F l v) (specialProjection F l v)
      (specialProjection_surjective F l v) beta.val,⟨beta,rfl⟩,?_⟩
    rw [← htheta]
    exact hbeta.symm

local instance : Nonempty (Fin chi.realization.dimension) := ⟨⟨0,chi.realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible

include hKL hn hPerfect hSimple in
theorem source_selector
    (hG : BrauerRealisationInput (ambient F l v))
    (hP : BrauerRealisationInput (parabolic F l v))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F l v))
    (hC : BrauerRealisationInput (parabolicSpecial F l v))
    (hL : BrauerRealisationInput (levi F l v))
    (hOmega : BrauerRealisationInput (SourceLinearMatchedCasesR6.cover chi))
    (hLower : BrauerRealisationInput (SourceLinearMatchedCasesR6.coverLower chi
      (specialParabolic F l v)
      (etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi))) :
    ∃ Q : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Index l v) F)
        chi.realization (automorphisms chi),
      ∃ E : specialParabolic F l v ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
        (∀ u, Q.pair.alpha.character (E u)=
          etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi u) := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) F) := hPerfect
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index l v)) := hSimple
  have hl := outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc
  apply SelfNormalizingSourceSelectorR6.source_selector chi chi.realization.representation
    (fun x => congrFun chi.realization_character x) (specialParabolic F l v)
    (etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi)
  · exact MarkedLinearParabolicNormalizerR6.specialParabolic_self_normalizing F l v p hl
  · have he : chi.realization.representation.character ∘ (specialParabolic F l v).subtype =
        fun u : specialParabolic F l v => chi u.val := by
      funext u
      exact congrFun chi.realization_character u.val
    exact (congrArg (characterInnerProduct
      (etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi :
        specialParabolic F l v → ℂ)) he).trans
      (original_pairing_one h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi)
  · exact full_innerProduct h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi hKL hn
  · exact lt_top_iff_ne_top.mpr (MarkedLinearParabolicProperR6.specialParabolic_ne_top F l v hl)
  · exact le_of_eq (original_field_eq h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi hG hP hN hC hL)
  · exact hOmega
  · exact hLower

end Feit.MarkedLinearOriginalSelectorR6

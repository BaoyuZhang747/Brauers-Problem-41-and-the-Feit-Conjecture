import Feit.E6TwistedOriginalFullAutBranchesR47
import Feit.E6TwistedOriginalCoverProjectionR48
import Feit.E6TwistedOriginalSubpacketCensusR48
import Feit.E6TwistedOriginalAllTwentyTwoR46
import Feit.E6TwistedRationalFullAutConclusionR47
import Feit.E6TwistedOriginalParabolicCompatibleR46

/-! Original twisted involution series, with the actual full-Aut rational
model in each principal branch and the stronger proper-parabolic compatible
witness in each cuspidal branch. Both branches use the SAME original cover
and covering character. The actual twenty-plus-two exhaustion selects the
source case; no extension or compatible return is assumed in either case. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalCoverConclusionsR48
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46
open E6TwistedOriginalBranchInputsR46 E6TwistedOriginalSeriesCensusR46
open E6TwistedOriginalAllTwentyTwoR46 E6TwistedTwoCommonReturnR45
open E6TwistedRationalFullAutConclusionR47 E6TwistedOriginalParabolicCompatibleR46
open E6TwistedOriginalFullAutBranchesR47 E6TwistedOriginalCoverProjectionR48
open E6OriginalCoverPacketTransportR46 E6OriginalCoverSeriesCensusR46
open E6CoverInvolutionCentralScalarR46 E6TwistedOriginalSubpacketCensusR48
open CentralInflationGeometryR11 CentralInflationTransportR34

local instance finiteAut {N : Type} [Group N] [Finite N] : Finite (MulAut N) :=
  Finite.of_injective (fun a : MulAut N => (a : N → N))
    (fun a b h => MulEquiv.ext (congrFun h))

variable {G : Type} [Group G] [Finite G] (phi : MulAut G)
variable (S : Subgroup G) [S.Normal] [IsMulCommutative (G ⧸ S)]
  (j : Ambient phi →* MulAut S)
  (hj : Function.Injective j) (hjsurj : Function.Surjective j)
  (hconj : ∀ a x, SemidirectProduct.inl ((j a x : S) : G) =
    a * SemidirectProduct.inl (x : G) * a⁻¹)

variable (B : Subgroup G) [Fintype B] (phiB : MulAut B)
  (hB : ∀ b : B, phi (b : G) = (phiB b : G))
  (theta : B → ℚ) (htheta : ∀ b, theta (phiB b) = theta b)
  {J : Type*}
  (carter : Module.Basis J ℚ (IntertwiningMap
    (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta))))
  (representative : J → G) (scale : J → ℚ)
  (hfixed : ∀ i, phi (representative i) = representative i)
  (hoperator : ∀ i, (carter i).toLinearMap = scale i •
    sandwichOperator (weightedAverage B theta)
      (MonoidAlgebra.single (representative i) (1 : ℚ)))
  (principal : PrincipalLabel → Irr G)
  (Rprincipal : ∀ l, PrincipalRangeInput B theta (principal l))
  (hprincipalDistinct : Function.Injective principal)
  {T : Type} [Group T] (s : T) (hs : orderOf s = 2)
  (rationalSeriesG : T → Set (Irr G))
  (hpartitionG : ∀ t v, ¬ IsConj t v → Disjoint (rationalSeriesG t) (rationalSeriesG v))
  (zG : (G ⧸ S →* ℂˣ) → T)
  (hzG : ∀ ell, ell ≠ 1 → orderOf (zG ell) = 3)
  (hcentralG : ∀ ell, ell ≠ 1 → zG ell ∈ Subgroup.center T)
  (htwistG : ∀ ell, ell ≠ 1 → ∀ c ∈ rationalSeriesG s,
    c.twist (ell.comp (QuotientGroup.mk' S)) ∈ rationalSeriesG (s * zG ell))
  (hmemberG : ∀ l, principal l ∈ rationalSeriesG s)
  (hBcover : ∀ g : G, ∃ x ∈ S, ∃ b ∈ B, x * b = g)
  (hBproper : S ⊓ B < S)

include Rprincipal hj hjsurj hconj hB htheta hfixed hoperator hprincipalDistinct hs
  hpartitionG hzG hcentralG htwistG hmemberG hBcover hBproper in
/-- Original clauses(i),(ii) and(iv), with the literal20/2 count and the same
covering-series character throughout. All chosen character equations are
derived from the published DL/subset dictionary, never assumed anew. -/
theorem original_twisted_cover_conclusions :
  letI : (originalS phi S).Normal := originalS_normal phi S j hconj
  ∀ (H : Subgroup (Ambient phi))
  (hHcover : originalS phi S ⊔ H = ⊤)
  (hHproper : originalS phi S ⊓ H < originalS phi S)
  (chi psi : Irr (normal phi))
  (Rcusp : CuspidalInput (normal phi) H (originalS phi S)
    (originalS_le_normal phi S) chi psi)
  [IsMulCommutative ((normal phi) ⧸ (originalS phi S).subgroupOf (normal phi))]
  (rationalSeriesD : T → Set (Irr (normal phi)))
  (hpartitionD : ∀ t v, ¬ IsConj t v → Disjoint (rationalSeriesD t) (rationalSeriesD v))
  (zD : ((normal phi) ⧸ (originalS phi S).subgroupOf (normal phi) →* ℂˣ) → T)
  (hzD : ∀ ell, ell ≠ 1 → orderOf (zD ell) = 3)
  (hcentralD : ∀ ell, ell ≠ 1 → zD ell ∈ Subgroup.center T)
  (htwistD : ∀ ell, ell ≠ 1 → ∀ c ∈ rationalSeriesD s,
    c.twist (ell.comp (QuotientGroup.mk' ((originalS phi S).subgroupOf (normal phi)))) ∈
      rationalSeriesD (s * zD ell))
  (hmemberD : ∀ b, branch chi psi b ∈ rationalSeriesD s)

  (series : Finset (Irr (normal phi)))
  (hprincipalIn : ∀ l, principalInNormal phi principal l ∈ series)
  (hchiIn : chi ∈ series) (hpsiIn : psi ∈ series)
  (principalSeries : Set (Irr (normal phi)))
  (hprincipalHC : ∀ l, principalInNormal phi principal l ∈ principalSeries)
  (hchiOut : chi ∉ principalSeries) (hpsiOut : psi ∉ principalSeries)
  (hseries : series.card = 22)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (lift : Ambient phi →* MulAut N)
    (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (hpacketMemberD : ∀ rho ∈ series, rho ∈ rationalSeriesD s)
    (coveringSeries : Set (Irr N))
    (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
    (hDL : ∀ c ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
      kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
        c (z : N) = (kappa z : ℂ) * c 1)
    (hsource : Set.range
      (coverMap ((originalS phi S).subgroupOf (normal phi)) s hs rationalSeriesD
        hpartitionD zD hzD hcentralD htwistD series hpacketMemberD
        (packetProjection phi S pi) (packetProjection_surjective phi S pi hpi)) =
      {c | c ∈ coveringSeries ∧ CentreTrivial c})
    (hA : BrauerRealisationInput (Ambient phi))
    (hD : BrauerRealisationInput (normal phi))
    (hH : BrauerRealisationInput H)
    (hDH : BrauerRealisationInput ((normal phi).subgroupOf H))
    (hCC : ∀ cov : coveringSeries, BrauerRealisationInput cov.val.realization.automorphismStabilizer)
    (hSub : ∀ U : Subgroup (Ambient phi), BrauerRealisationInput U)
    (hCSub : ∀ cov : coveringSeries, ∀ U : Subgroup cov.val.realization.automorphismStabilizer,
      BrauerRealisationInput U)
    (hAut : BrauerRealisationInput (MulAut N))
    (hAutSub : ∀ U : Subgroup (MulAut N), BrauerRealisationInput U),
    let selected := sourceOf ((originalS phi S).subgroupOf (normal phi)) s hs rationalSeriesD
      hpartitionD zD hzD hcentralD htwistD series hpacketMemberD
      (packetProjection phi S pi) (packetProjection_surjective phi S pi hpi)
      coveringSeries hcentre hDL hsource
    (Nat.card coveringSeries = 22 ∧
      ∀ cov ∈ coveringSeries, ∃ X : OrdinaryIrreducibleCharacter N,
        Irr.ofOrdinary X = cov ∧ ∀ n ∈ Subgroup.center N, X.representation n = 1) ∧
    Nat.card {cov : coveringSeries // ∃ l, (selected cov).val = principalInNormal phi principal l} = 20 ∧
    Nat.card {cov : coveringSeries // ∃ b, (selected cov).val = branch chi psi b} = 2 ∧
    ∀ cov : coveringSeries,
      ((∃ l, (selected cov).val = principalInNormal phi principal l ∧
        RationalFullAutConclusion cov.val.realization) ∨
       ∃ b : Bool, (selected cov).val = branch chi psi b ∧
        ∃ (X0 : OrdinaryIrreducibleCharacter (Ambient phi))
          (Y0 : OrdinaryIrreducibleCharacter H),
        (∀ m : (normal phi).subgroupOf H, Y0.character (m : H) =
          E6TwistedCuspidalLambdaR46.lambda Rcusp.projection Rcusp.hprojection Rcusp.line Rcusp.tau m) ∧
        ProperCompatibleConclusion (originalS phi S) H (originalProjection phi S pi)
          (originalProjection_surjective phi S pi hpi) cov.val.realization X0 Y0 hAut hAutSub) ∧
      (∃ P : CyclotomicMatchedPairRealization N cov.val.realization
          cov.val.realization.automorphismStabilizer, P.pair.alpha.field = ⊥) := by
  letI : (originalS phi S).Normal := originalS_normal phi S j hconj
  intro H hHcover hHproper chi psi Rcusp hCommD rationalSeriesD hpartitionD zD hzD hcentralD htwistD hmemberD
  intro series hprincipalIn hchiIn hpsiIn principalSeries hprincipalHC hchiOut hpsiOut hseries
  intro N instGroupN instFiniteN instPerfectN pi hpi hker lift hlift
  intro hpacketMemberD coveringSeries hcentre hDL hsource hA hD hH hDH hCC hSub hCSub hAut hAutSub
  let selected := sourceOf ((originalS phi S).subgroupOf (normal phi)) s hs rationalSeriesD
      hpartitionD zD hzD hcentralD htwistD series hpacketMemberD
      (packetProjection phi S pi) (packetProjection_surjective phi S pi hpi)
      coveringSeries hcentre hDL hsource
  change (Nat.card coveringSeries = 22 ∧
      ∀ cov ∈ coveringSeries, ∃ X : OrdinaryIrreducibleCharacter N,
        Irr.ofOrdinary X = cov ∧ ∀ n ∈ Subgroup.center N, X.representation n = 1) ∧
    Nat.card {cov : coveringSeries // ∃ l, (selected cov).val = principalInNormal phi principal l} = 20 ∧
    Nat.card {cov : coveringSeries // ∃ b, (selected cov).val = branch chi psi b} = 2 ∧
    ∀ cov : coveringSeries,
      ((∃ l, (selected cov).val = principalInNormal phi principal l ∧
        RationalFullAutConclusion cov.val.realization) ∨
       ∃ b : Bool, (selected cov).val = branch chi psi b ∧
        ∃ (X0 : OrdinaryIrreducibleCharacter (Ambient phi))
          (Y0 : OrdinaryIrreducibleCharacter H),
        (∀ m : (normal phi).subgroupOf H, Y0.character (m : H) =
          E6TwistedCuspidalLambdaR46.lambda Rcusp.projection Rcusp.hprojection Rcusp.line Rcusp.tau m) ∧
        ProperCompatibleConclusion (originalS phi S) H (originalProjection phi S pi)
          (originalProjection_surjective phi S pi hpi) cov.val.realization X0 Y0 hAut hAutSub) ∧
      (∃ P : CyclotomicMatchedPairRealization N cov.val.realization
          cov.val.realization.automorphismStabilizer, P.pair.alpha.field = ⊥)
  refine ⟨?_, ?_⟩
  · exact E6OriginalCoverInvolutionConclusionR46.original_cover_involution_two
      ((originalS phi S).subgroupOf (normal phi)) s hs rationalSeriesD
      hpartitionD zD hzD hcentralD htwistD series hpacketMemberD
      (packetProjection phi S pi) (packetProjection_surjective phi S pi hpi) hseries
      ((packetProjection_kernel phi S pi).trans hker) coveringSeries hcentre hDL hsource
  · have hcount (p : {rho // rho ∈ series} → Prop) :=
      sourceOf_subpacket_card ((originalS phi S).subgroupOf (normal phi)) s hs rationalSeriesD
        hpartitionD zD hzD hcentralD htwistD series hpacketMemberD
        (packetProjection phi S pi) (packetProjection_surjective phi S pi hpi)
        coveringSeries hcentre hDL hsource p
    refine ⟨?_, ?_, ?_⟩
    · exact (hcount (fun c => ∃ l, c.val = principalInNormal phi principal l)).trans
        (original_principal_subpacket_card series (principalInNormal phi principal) chi psi
          hprincipalIn hchiIn hpsiIn (principalInNormal_injective phi principal hprincipalDistinct)
          principalSeries hprincipalHC hchiOut hpsiOut Rcusp.q Rcusp.r Rcusp.hq Rcusp.hr Rcusp.hGM hseries)
    · exact (hcount (fun c => ∃ b, c.val = branch chi psi b)).trans
        (original_cuspidal_subpacket_card series (principalInNormal phi principal) chi psi
          hprincipalIn hchiIn hpsiIn (principalInNormal_injective phi principal hprincipalDistinct)
          principalSeries hprincipalHC hchiOut hpsiOut Rcusp.q Rcusp.r Rcusp.hq Rcusp.hr Rcusp.hGM hseries)
    · intro cov
      have hchiN (n : N) : cov.val.realization.character n =
          (selected cov).val (normalEquiv phi (pi n : G)) := by
        have hc := sourceOf_character ((originalS phi S).subgroupOf (normal phi)) s hs rationalSeriesD
          hpartitionD zD hzD hcentralD htwistD series hpacketMemberD
          (packetProjection phi S pi) (packetProjection_surjective phi S pi hpi)
          coveringSeries hcentre hDL hsource cov n
        rw [packetProjection_value] at hc
        exact hc
      constructor
      · exact original_twisted_full_aut_branches phi S j hj hjsurj hconj
          B phiB hB theta htheta carter representative scale hfixed hoperator
          principal Rprincipal hprincipalDistinct s hs rationalSeriesG hpartitionG zG hzG hcentralG htwistG hmemberG
          H hHcover hHproper chi psi Rcusp rationalSeriesD hpartitionD zD hzD hcentralD htwistD hmemberD
          series hprincipalIn hchiIn hpsiIn principalSeries hprincipalHC hchiOut hpsiOut hseries
          (selected cov).val (selected cov).property pi hpi hker lift hlift cov.val.realization hchiN
          hA hD hH hDH (hCC cov) (hCSub cov) hAut hAutSub
      · exact original_twisted_twenty_two_full_matched phi S j hj hjsurj hconj
          B phiB hB theta htheta carter representative scale hfixed hoperator
          principal Rprincipal hprincipalDistinct s hs rationalSeriesG hpartitionG zG hzG hcentralG htwistG hmemberG
          hBcover hBproper H hHcover hHproper chi psi Rcusp rationalSeriesD hpartitionD zD hzD hcentralD htwistD hmemberD
          series hprincipalIn hchiIn hpsiIn principalSeries hprincipalHC hchiOut hpsiOut hseries
          (selected cov).val (selected cov).property pi hpi hker lift hlift cov.val.realization hchiN
          hA hD hH hDH (hCC cov) hSub (hCSub cov)
end Feit.E6TwistedOriginalCoverConclusionsR48

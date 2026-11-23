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
namespace Feit.E6TwistedOriginalFullAutBranchesR47
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46
open E6TwistedOriginalBranchInputsR46 E6TwistedOriginalSeriesCensusR46
open E6TwistedOriginalAllTwentyTwoR46 E6TwistedTwoCommonReturnR45
open E6TwistedRationalFullAutConclusionR47 E6TwistedOriginalParabolicCompatibleR46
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
  hpartitionG hzG hcentralG htwistG hmemberG in
theorem original_twisted_full_aut_branches :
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
    (rho : Irr (normal phi)) (hrho : rho ∈ series)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (lift : Ambient phi →* MulAut N)
    (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = rho (normalEquiv phi (pi n : G)))
    (hA : BrauerRealisationInput (Ambient phi))
    (hD : BrauerRealisationInput (normal phi))
    (hH : BrauerRealisationInput H)
    (hDH : BrauerRealisationInput ((normal phi).subgroupOf H))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (hAut : BrauerRealisationInput (MulAut N))
    (hAutSub : ∀ U : Subgroup (MulAut N), BrauerRealisationInput U),
    (∃ l, rho = principalInNormal phi principal l ∧ RationalFullAutConclusion chiN) ∨
      ∃ b : Bool, rho = branch chi psi b ∧
        ∃ (X0 : OrdinaryIrreducibleCharacter (Ambient phi))
          (Y0 : OrdinaryIrreducibleCharacter H),
        (∀ m : (normal phi).subgroupOf H, Y0.character (m : H) =
          E6TwistedCuspidalLambdaR46.lambda Rcusp.projection Rcusp.hprojection Rcusp.line Rcusp.tau m) ∧
        ProperCompatibleConclusion (originalS phi S) H (originalProjection phi S pi)
          (originalProjection_surjective phi S pi hpi) chiN X0 Y0 hAut hAutSub := by
  letI : (originalS phi S).Normal := originalS_normal phi S j hconj
  intro H hHcover hHproper chi psi Rcusp hCommD rationalSeriesD hpartitionD zD hzD hcentralD htwistD hmemberD
  intro series hprincipalIn hchiIn hpsiIn principalSeries hprincipalHC hchiOut hpsiOut hseries
  intro rho hrho N instGroupN instFiniteN instPerfectN pi hpi hker lift hlift chiN hchiN
  intro hA hD hH hDH hCC hCSub hAut hAutSub
  have hcusp (b : Bool) (hb : rho = branch chi psi b) :
      ∃ (X0 : OrdinaryIrreducibleCharacter (Ambient phi)) (Y0 : OrdinaryIrreducibleCharacter H),
        (∀ m : (normal phi).subgroupOf H, Y0.character (m : H) =
          E6TwistedCuspidalLambdaR46.lambda Rcusp.projection Rcusp.hprojection Rcusp.line Rcusp.tau m) ∧
        ProperCompatibleConclusion (originalS phi S) H (originalProjection phi S pi)
          (originalProjection_surjective phi S pi hpi) chiN X0 Y0 hAut hAutSub := by
    exact original_cuspidal_parabolic_compatible
      (normal phi) H (originalS phi S) (originalS_le_normal phi S) hHcover hHproper
      chi psi Rcusp s hs rationalSeriesD hpartitionD zD hzD hcentralD htwistD hmemberD
      (originalProjection phi S pi) (originalProjection_surjective phi S pi hpi)
      ((originalProjection_kernel phi S pi).trans hker)
      (originalActor phi S j) (originalActor_injective phi S j hj)
      (originalActor_surjective phi S j hjsurj)
      (originalActor_conjugation phi S j hconj) lift
      (originalProjection_lift phi S j pi lift hlift) b chiN
      (by
        intro n
        rw [originalProjection_in_normal]
        exact (hchiN n).trans (congrArg (fun c : Irr (normal phi) =>
          c (normalEquiv phi (pi n : G))) hb)) hA hD hH hDH hCC hCSub hAut hAutSub
  rcases original_twenty_two_exhaustion series (principalInNormal phi principal) chi psi
    hprincipalIn hchiIn hpsiIn (principalInNormal_injective phi principal hprincipalDistinct)
    principalSeries hprincipalHC hchiOut hpsiOut
    Rcusp.q Rcusp.r Rcusp.hq Rcusp.hr Rcusp.hGM hseries rho hrho with h | h | h
  · obtain ⟨l,hl⟩ := h
    refine Or.inl ⟨l,hl,?_⟩
    exact original_principal_rational_full_aut
      B phi phiB hB theta htheta carter representative scale hfixed hoperator
      (principal l) (Rprincipal l) S s hs rationalSeriesG hpartitionG zG hzG hcentralG
      htwistG (hmemberG l) pi hpi hker j hj hjsurj hconj lift hlift
      chiN (by
        intro n
        rw [hchiN,hl]
        simp only [principalInNormal, VirtualFiberProduct.pullbackIrr_apply,
          MulEquiv.symm_apply_apply])
  · exact Or.inr ⟨false,by simpa [branch] using h,hcusp false (by simpa [branch] using h)⟩
  · exact Or.inr ⟨true,by simpa [branch] using h,hcusp true (by simpa [branch] using h)⟩

end Feit.E6TwistedOriginalFullAutBranchesR47

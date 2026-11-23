import Feit.E6TwistedOriginalAmbientR46
import Feit.E6TwistedOriginalBranchInputsR46
import Feit.E6TwistedOriginalSeriesCensusR46

/-! The full original twisted E6 involution series. Native exhaustion of
twenty principal traces and the two rank-one traces selects a branch; raw
Carter/Geck range data or raw cuspidal Levi data construct its full covering
character matched pair. Both branches use the SAME cyclic ambient, normal
G, embedded S, prescribed cover pi and prescribed chiN. Neither branch
matched conclusion is a premise. Exact source applications remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalAllTwentyTwoR46
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46
open E6TwistedOriginalBranchInputsR46 E6TwistedOriginalSeriesCensusR46
open E6TwistedTwoCommonReturnR45 VirtualFiberProduct
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {G : Type} [Group G] [Finite G] (phi : MulAut G)

def principalInNormal (principal : PrincipalLabel → Irr G) (l : PrincipalLabel) :
    Irr (normal phi) := pullbackIrr (normalEquiv phi).symm (principal l)

theorem principalInNormal_injective (principal : PrincipalLabel → Irr G)
    (h : Function.Injective principal) :
    Function.Injective (principalInNormal phi principal) := by
  intro i j hij
  apply h
  apply Irr.ext
  intro g
  have hval := congrArg (fun c : Irr (normal phi) => c (normalEquiv phi g)) hij
  simpa only [principalInNormal, pullbackIrr_apply, MulEquiv.symm_apply_apply] using hval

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
/-- Every actual twisted involution trace, using derived normality of the
literal embedded S and the SAME prescribed covering character. -/
theorem original_twisted_twenty_two_full_matched :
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
    (hSub : ∀ U : Subgroup (Ambient phi), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U),
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = ⊥ := by
  letI : (originalS phi S).Normal := originalS_normal phi S j hconj
  intro H hHcover hHproper chi psi Rcusp hCommD rationalSeriesD hpartitionD zD hzD hcentralD htwistD hmemberD
  intro series hprincipalIn hchiIn hpsiIn principalSeries hprincipalHC hchiOut hpsiOut hseries
  intro rho hrho N instGroupN instFiniteN instPerfectN pi hpi hker lift hlift chiN hchiN hA hD hH hDH hCC hSub hCSub
  have hcusp (b : Bool) (hb : rho = branch chi psi b) :
      ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        P.pair.alpha.field = ⊥ := by
    exact original_cuspidal_matched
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
          c (normalEquiv phi (pi n : G))) hb)) hA hD hH hDH hCC hCSub
  rcases original_twenty_two_exhaustion series (principalInNormal phi principal) chi psi
    hprincipalIn hchiIn hpsiIn (principalInNormal_injective phi principal hprincipalDistinct)
    principalSeries hprincipalHC hchiOut hpsiOut
    Rcusp.q Rcusp.r Rcusp.hq Rcusp.hr Rcusp.hGM hseries rho hrho with h | h | h
  · obtain ⟨l, hl⟩ := h
    obtain ⟨P, hP, _⟩ := original_principal_matched
      B phi phiB hB theta htheta carter representative scale hfixed hoperator
      (principal l) (Rprincipal l) S s hs rationalSeriesG hpartitionG zG hzG hcentralG
      htwistG (hmemberG l) hBcover hBproper pi hpi hker j hj hjsurj hconj lift hlift
      chiN (by
        intro n
        rw [hchiN, hl]
        simp only [principalInNormal, pullbackIrr_apply, MulEquiv.symm_apply_apply])
      hA hCC hSub hCSub
    exact ⟨P, hP⟩
  · exact hcusp false (by simpa [branch] using h)
  · exact hcusp true (by simpa [branch] using h)

end Feit.E6TwistedOriginalAllTwentyTwoR46

import Feit.E6TwistedCuspidalLambdaR46
import Feit.E6TwistedTwoRankOneMatchedR46

/-! Twisted E6 Step 4 full original conclusion from the SAME unique
unipotent cuspidal Levi character and its rational quadratic twist.
The original parabolic character is constructed by inflation. Its
coefficient and ambient-domain invariance are derived, and the published
rank-one degree ratio supplies unequal constituent degrees. The original
Levi projection, source predicate covariance, HC decomposition and
series/cover geometry remain precise inputs. No lower extension,
common-return witness or matched conclusion is an assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedTwoCuspidalMatchedR46
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open CentralInflationGeometryR11 CentralInflationTransportR34
open E6TwistedTwoOriginalMatchedR45
variable {A : Type} [Group A] [Finite A]

theorem original_two_matched_from_cuspidal
    (D H S : Subgroup A) [D.Normal] [S.Normal] [IsCyclic (A ⧸ D)]
    (hSD : S ≤ D) (hcover : S ⊔ H = ⊤) (hproper : S ⊓ H < S)
    {L : Type} [Group L] [Finite L]
    (projection : D.subgroupOf H →* L) (hprojection : Function.Surjective projection)
    (line : L →* ℚˣ) (tau : Irr L)
    (unipotentCuspidal : Irr L → Prop) (htau : unipotentCuspidal tau)
    (hunique : ∀ eta, unipotentCuspidal eta → eta = tau)
    (hL : BrauerRealisationInput L)
    (hcoeff : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) eta,
      unipotentCuspidal eta → unipotentCuspidal (Irr.galoisConjugate hL sigma eta))
    (leviAction : H →* MulAut L)
    (hsquare : ∀ a m, projection (conjugationAction (D.subgroupOf H) a m) =
      leviAction a (projection m))
    (hline : ∀ a l, line (leviAction a l) = line l)
    (hdom : ∀ a eta, unipotentCuspidal eta →
      unipotentCuspidal (Irr.domainConjugate (leviAction a) eta))
    (chi psi : Irr D) (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨
      chi.degree = q ^ r * psi.degree)
    (hdecomp : inducedCharacterFunction (H.subgroupOf D)
      (intersectionCharacter D H (E6TwistedCuspidalLambdaR46.lambda projection hprojection line tau)) = fun d => chi d + psi d)
    {J : Type} [Group J] (iJ : J →* (S ⊓ H : Subgroup A))
    (hJ : Representation.IsIrreducible
      (((E6TwistedCuspidalLambdaR46.lambda projection hprojection line tau).realization.representation.comp (lowerMap D H S hSD)).comp iJ))
    [IsMulCommutative (D ⧸ S.subgroupOf D)]
    {T : Type} [Group T] (s : T) (hs : orderOf s = 2)
    (series : T → Set (Irr D))
    (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
    (z : (D ⧸ S.subgroupOf D →* ℂˣ) → T)
    (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
    (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center T)
    (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
      c.twist (ell.comp (QuotientGroup.mk' (S.subgroupOf D))) ∈ series (s * z ell))
    (hmember : ∀ b, branch chi psi b ∈ series s)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut S) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a x, (j a x : A) = a * (x : A) * a⁻¹)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (b : Bool) (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = branch chi psi b
      ⟨(pi n : A), hSD (pi n).property⟩)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hH : BrauerRealisationInput H) (hDH : BrauerRealisationInput (D.subgroupOf H))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = ⊥ := by
  exact E6TwistedTwoRankOneMatchedR46.original_two_matched_from_rank_one
    D H S hSD hcover hproper
    (E6TwistedCuspidalLambdaR46.lambda projection hprojection line tau)
    (fun a m => E6TwistedCuspidalLambdaR46.domain_fixed projection hprojection line tau
      unipotentCuspidal htau hunique (conjugationAction (D.subgroupOf H) a)
      (leviAction a) (hsquare a) (hline a) (hdom a) m)
    (fun sigma m => E6TwistedCuspidalLambdaR46.coefficient_fixed projection hprojection
      line tau unipotentCuspidal htau hunique hL sigma (hcoeff sigma) m)
    chi psi q r hq hr hGM hdecomp iJ hJ s hs series hpartition z hz hcentral htwist hmember
    pi hpi hker j hj hjsurj hconj lift hlift b chiN hchiN
    hA hD hH hDH hCC hCSub

end Feit.E6TwistedTwoCuspidalMatchedR46

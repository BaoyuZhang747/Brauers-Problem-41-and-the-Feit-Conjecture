import Feit.E6TwistedTwoHeckeDegreesR46
import Feit.E6TwistedTwoOriginalMatchedR45

/-! Original twisted E6 Step4 full-cover conclusion using the published
rank-one degree ratio rather than a separate unequal-degree assumption.
The SAME inducing character, two constituents, covering character and
full natural action are passed to the already constructed matched pair. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedTwoRankOneMatchedR46
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open CentralInflationGeometryR11 CentralInflationTransportR34
open E6TwistedTwoOriginalMatchedR45
variable {A : Type} [Group A] [Finite A]

theorem original_two_matched_from_rank_one
    (D H S : Subgroup A) [D.Normal] [S.Normal] [IsCyclic (A ⧸ D)]
    (hSD : S ≤ D) (hcover : S ⊔ H = ⊤) (hproper : S ⊓ H < S)
    (theta : Irr (D.subgroupOf H))
    (htheta : ∀ a : H, ∀ m : D.subgroupOf H,
      theta (conjugationAction (D.subgroupOf H) a m) = theta m)
    (hcoeff : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) m,
      sigma (theta.closureValue m) = theta.closureValue m)
    (chi psi : Irr D) (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨
      chi.degree = q ^ r * psi.degree)
    (hdecomp : inducedCharacterFunction (H.subgroupOf D)
      (intersectionCharacter D H theta) = fun d => chi d + psi d)
    {J : Type} [Group J] (iJ : J →* (S ⊓ H : Subgroup A))
    (hJ : Representation.IsIrreducible
      ((theta.realization.representation.comp (lowerMap D H S hSD)).comp iJ))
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
  exact E6TwistedTwoOriginalMatchedR45.original_two_matched
    D H S hSD hcover hproper theta htheta hcoeff chi psi
    (E6TwistedTwoHeckeDegreesR46.degree_ne chi psi q r hq hr hGM)
    hdecomp iJ hJ s hs series hpartition z hz hcentral htwist hmember
    pi hpi hker j hj hjsurj hconj lift hlift b chiN hchiN
    hA hD hH hDH hCC hCSub

end Feit.E6TwistedTwoRankOneMatchedR46

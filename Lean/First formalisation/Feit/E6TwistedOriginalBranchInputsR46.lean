import Feit.E6TwistedOriginalBorelMatchedR45
import Feit.E6TwistedTwoCuspidalMatchedR46
import Feit.E6TwistedCuspidalLowerRestrictionR46

/-! Raw original inputs for the twisted E6 twenty-plus-two assembly.
The principal record contains the actual rational range and its Geck trace
identification. The cuspidal record contains the actual Levi projection,
unique unipotent tau, quadratic line, HC decomposition and original source
restriction. Neither record has an extension or matched-pair outcome field.
Record forwarding carries no separate manuscript coverage credit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6TwistedOriginalBranchInputsR46
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open CentralInflationGeometryR11 CentralInflationTransportR34
open E6TwistedTwoOriginalMatchedR45

attribute [local instance] E6TwistedOriginalRationalRangeR45.rangeAddCommGroup
  E6TwistedOriginalRationalRangeR45.rangeFiniteDimensional

structure PrincipalRangeInput {G : Type} [Group G] [Finite G]
    (B : Subgroup G) [Fintype B] (theta : B → ℚ) (chi : Irr G) where
  u : IntertwiningMap (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta))
  hGeck : Representation.IsIrreducible
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
      (G := G) (M := E6TwistedOriginalRationalRangeR45.Range B theta u)
      u.range.toRepresentation)
  htrace : ∀ g, (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
      (G := G) (M := E6TwistedOriginalRationalRangeR45.Range B theta u)
      u.range.toRepresentation).character g = chi g

section Principal
variable {G : Type} {J : Type*} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B] (phi : MulAut G) (phiB : MulAut B)
  (hB : ∀ b : B, phi (b : G) = (phiB b : G))
  (theta : B → ℚ) (htheta : ∀ b, theta (phiB b) = theta b)
  (carter : Module.Basis J ℚ (IntertwiningMap
    (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta))))
  (representative : J → G) (scale : J → ℚ)
  (hfixed : ∀ j, phi (representative j) = representative j)
  (hoperator : ∀ j, (carter j).toLinearMap = scale j •
    sandwichOperator (weightedAverage B theta)
      (MonoidAlgebra.single (representative j) (1 : ℚ)))
  (chi : Irr G) (R : PrincipalRangeInput B theta chi)
  {T : Type} [Group T] (S : Subgroup G) [S.Normal]
  [IsMulCommutative (G ⧸ S)] (s : T) (hs : orderOf s = 2)
  (series : T → Set (Irr G))
  (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
  (z : (G ⧸ S →* ℂˣ) → T)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center T)
  (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
    c.twist (ell.comp (QuotientGroup.mk' S)) ∈ series (s * z ell))
  (hmember : chi ∈ series s)

include R hB htheta hfixed hoperator hs hpartition hz hcentral htwist hmember in
theorem original_principal_matched
    (hcover : ∀ g : G, ∃ x ∈ S, ∃ b ∈ B, x * b = g)
    (hproper : S ⊓ B < S)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (j : CyclicAutomorphismAmbient.Ambient phi →* MulAut S)
    (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a x, SemidirectProduct.inl ((j a x : S) : G) =
      a * SemidirectProduct.inl (x : G) * a⁻¹)
    (lift : CyclicAutomorphismAmbient.Ambient phi →* MulAut N)
    (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi (pi n))
    (hA : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phi))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hSub : ∀ U : Subgroup (CyclicAutomorphismAmbient.Ambient phi), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  exact E6TwistedOriginalBorelMatchedR45.original_twisted_rational_matched
    B phi phiB hB theta htheta carter representative scale hfixed hoperator
    R.u R.hGeck chi.realization (by simpa only [Irr.realization_character] using R.htrace)
    S s hs series hpartition z hz hcentral htwist
    (by simpa only [Irr.ofOrdinary_realization] using hmember)
    hcover hproper pi hpi hker j hj hjsurj hconj lift hlift chiN
    (by simpa only [Irr.realization_character] using hchiN) hA hCC hSub hCSub
end Principal

structure CuspidalInput {A : Type} [Group A] [Finite A]
    (D H S : Subgroup A) [D.Normal] [S.Normal]
    (hSD : S ≤ D) (chi psi : Irr D) where
  L : Type
  [groupL : Group L]
  [finiteL : Finite L]
  projection : D.subgroupOf H →* L
  hprojection : Function.Surjective projection
  line : L →* ℚˣ
  tau : Irr L
  unipotentCuspidal : Irr L → Prop
  htau : unipotentCuspidal tau
  hunique : ∀ eta, unipotentCuspidal eta → eta = tau
  hL : BrauerRealisationInput L
  hcoeff : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) eta,
    unipotentCuspidal eta → unipotentCuspidal (Irr.galoisConjugate hL sigma eta)
  leviAction : H →* MulAut L
  hsquare : ∀ a m, projection (conjugationAction (D.subgroupOf H) a m) =
    leviAction a (projection m)
  hline : ∀ a l, line (leviAction a l) = line l
  hdom : ∀ a eta, unipotentCuspidal eta →
    unipotentCuspidal (Irr.domainConjugate (leviAction a) eta)
  q : ℕ
  r : ℕ
  hq : 1 < q
  hr : 0 < r
  hGM : psi.degree = q ^ r * chi.degree ∨ chi.degree = q ^ r * psi.degree
  hdecomp : inducedCharacterFunction (H.subgroupOf D)
    (intersectionCharacter D H (E6TwistedCuspidalLambdaR46.lambda projection hprojection line tau)) =
      fun d => chi d + psi d
  U : Subgroup L
  iU : U →* (S ⊓ H : Subgroup A)
  hUprojection : ∀ u, projection (lowerMap D H S hSD (iU u)) = (u : L)
  hUline : ∀ u : U, line (u : L) = 1
  hGMrestriction : Representation.IsIrreducible (tau.realization.representation.comp U.subtype)

attribute [instance] CuspidalInput.groupL CuspidalInput.finiteL

theorem original_cuspidal_matched {A : Type} [Group A] [Finite A]
    (D H S : Subgroup A) [D.Normal] [S.Normal] [IsCyclic (A ⧸ D)]
    (hSD : S ≤ D) (hcover : S ⊔ H = ⊤) (hproper : S ⊓ H < S)
    (chi psi : Irr D) (R : CuspidalInput D H S hSD chi psi)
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
  exact E6TwistedTwoCuspidalMatchedR46.original_two_matched_from_cuspidal
    D H S hSD hcover hproper R.projection R.hprojection R.line R.tau
    R.unipotentCuspidal R.htau R.hunique R.hL R.hcoeff R.leviAction
    R.hsquare R.hline R.hdom chi psi R.q R.r R.hq R.hr R.hGM R.hdecomp R.iU
    (E6TwistedCuspidalLowerRestrictionR46.original_lower_map_restriction D H S hSD
      R.projection R.hprojection R.line R.tau R.U R.iU R.hUprojection R.hUline R.hGMrestriction)
    s hs series hpartition z hz hcentral htwist hmember
    pi hpi hker j hj hjsurj hconj lift hlift b chiN hchiN hA hD hH hDH hCC hCSub

end Feit.E6TwistedOriginalBranchInputsR46

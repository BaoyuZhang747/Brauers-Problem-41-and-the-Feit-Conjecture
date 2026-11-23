import Feit.E6TwistedOriginalBranchInputsR46
import Feit.E6TwistedOriginalFullAutR46

/-! The original principal-range source gives an actual rational model
on literal full Aut(N). Retain the representation, its complex trace and
the SAME original covering character in a compact proposition used for
the original twenty-plus-two series composition. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6TwistedRationalFullAutConclusionR47
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6TwistedOriginalBranchInputsR46 E6TwistedOriginalFullActorModelR46
open E6FullAutomorphismModelTransportR46
attribute [local instance] E6TwistedOriginalRationalRangeR45.rangeAddCommGroup
  E6TwistedOriginalRationalRangeR45.rangeFiniteDimensional

def RationalFullAutConclusion {N : Type} [Group N]
    (chiN : OrdinaryIrreducibleCharacter N) : Prop :=
  chiN.automorphismStabilizer = ⊤ ∧
    ∃ V : Type, ∃ instAdd : AddCommGroup V,
      letI := instAdd
      ∃ instModule : Module ℚ V,
      letI := instModule
      ∃ instFinite : FiniteDimensional ℚ V,
      letI := instFinite
      ∃ R : Representation ℚ (MulAut N) V,
      ∃ Y : OrdinaryIrreducibleCharacter (MulAut N),
        Y.field = ⊥ ∧
        Y.character = (IntegralReduction.baseChange (O := ℚ) (k := ℂ) R).character ∧
        ∀ n, Y.character (MulAut.conj n) = chiN.character n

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
theorem original_principal_rational_full_aut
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
    (hchiN : ∀ n, chiN.character n = chi (pi n)) :
    RationalFullAutConclusion chiN := by
  obtain ⟨hfull,e,he,Y,hY,hmodel,hinner⟩ :=
    E6TwistedOriginalFullAutR46.original_twisted_full_aut
      B phi phiB hB theta htheta carter representative scale hfixed hoperator
      R.u R.hGeck chi.realization (by simpa only [Irr.realization_character] using R.htrace)
      S s hs series hpartition z hz hcentral htwist
      (by simpa only [Irr.ofOrdinary_realization] using hmember)
      pi hpi hker j hj hjsurj hconj lift hlift chiN
      (by simpa only [Irr.realization_character] using hchiN)
  exact ⟨hfull,E6TwistedOriginalRationalRangeR45.Range B theta R.u,
    inferInstance,inferInstance,inferInstance,
    fullGroupModel chiN hfull (fullActorModel chiN
      (E6TwistedOriginalRationalRangeR45.rationalExtension
        B phi phiB hB theta htheta carter representative scale hfixed hoperator R.u) e),
    Y,hY,hmodel,hinner⟩

end Feit.E6TwistedRationalFullAutConclusionR47

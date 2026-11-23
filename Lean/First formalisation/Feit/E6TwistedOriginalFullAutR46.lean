import Feit.E6TwistedOriginalFullActorModelR46
import Feit.E6FullAutomorphismModelTransportR46

/-! Twisted E6 Step3 on literal Aut(N), with the explicit SAME rational
primitive-range model. Both full-stabilizer equality and the full-group
extension are derived from original source inputs; no character invariance,
upper extension, rational model or actor-equivalence is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6TwistedOriginalFullAutR46
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient E6LiteralNormalRestrictionR44
open E6TwistedOriginalFullActorModelR46 E6FullAutomorphismModelTransportR46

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
  (u : IntertwiningMap (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta)))

attribute [local instance] E6TwistedOriginalRationalRangeR45.rangeAddCommGroup
  E6TwistedOriginalRationalRangeR45.rangeFiniteDimensional

variable (hGeck : Representation.IsIrreducible
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
      (G := G) (M := E6TwistedOriginalRationalRangeR45.Range B theta u)
      u.range.toRepresentation))
  (chi : OrdinaryIrreducibleCharacter G)
  (hchi : ∀ g, (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
      (G := G) (M := E6TwistedOriginalRationalRangeR45.Range B theta u)
      u.range.toRepresentation).character g = chi.character g)

variable {H : Type} [Group H] (S : Subgroup G) [S.Normal]
  [IsMulCommutative (G ⧸ S)] (s : H) (hs : orderOf s = 2)
  (series : H → Set (Irr G))
  (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
  (z : (G ⧸ S →* ℂˣ) → H)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center H)
  (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
    c.twist (ell.comp (QuotientGroup.mk' S)) ∈ series (s * z ell))
  (hmember : Irr.ofOrdinary chi ∈ series s)

include hB htheta hfixed hoperator hGeck hchi hs hpartition hz hcentral htwist hmember in
theorem original_twisted_full_aut
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (lift : Ambient phi →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.character (pi n)) :
    ∃ hfull : chiN.automorphismStabilizer = ⊤,
      ∃ e : Ambient phi ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      ∃ Y : OrdinaryIrreducibleCharacter (MulAut N),
        Y.field = ⊥ ∧
        Y.character = (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
          (fullGroupModel chiN hfull (fullActorModel chiN
            (E6TwistedOriginalRationalRangeR45.rationalExtension
              B phi phiB hB theta htheta carter representative scale hfixed hoperator u) e))).character ∧
        ∀ n, Y.character (MulAut.conj n) = chiN.character n := by
  obtain ⟨e,he,Xi,hfield,hmodel,hinner⟩ := original_twisted_full_actor_model
    B phi phiB hB theta htheta carter representative scale hfixed hoperator u
    hGeck chi hchi S s hs series hpartition z hz hcentral htwist hmember
    pi hpi hker j hj hjsurj hconj lift hlift chiN hchiN
  have hfull := original_stabilizer_top pi hpi hker chiN j hjsurj lift hlift e he
  obtain ⟨Y,hYfield,hYmodel,hYinner⟩ := model_on_full_automorphism_group chiN hfull
    (fullActorModel chiN (E6TwistedOriginalRationalRangeR45.rationalExtension
      B phi phiB hB theta htheta carter representative scale hfixed hoperator u) e)
    Xi hmodel hinner
  exact ⟨hfull,e,he,Y,hYfield.trans hfield,hYmodel,hYinner⟩

end Feit.E6TwistedOriginalFullAutR46

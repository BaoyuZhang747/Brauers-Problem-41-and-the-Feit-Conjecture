import Feit.E6TwistedOriginalRationalRangeR45
import Feit.E6InvolutionOriginalRestrictionR44
import Feit.E6SameUpperFullActorR44

/-! Twisted E6 involution Step3 on the FULL original covering actor.
The literal rational primitive-range representation is transported along
the natural actor equivalence derived from the SAME original constituent.
Its complexification affords the extending character; rationality is not
used as a substitute for an explicit rational model. Source geometry,
Carter/Geck inputs and the twenty-label allocation remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6TwistedOriginalFullActorModelR46
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient E6LiteralNormalRestrictionR44
open CentralInflationGeometryR11 CentralInflationTransportR34

/-- Pullback of the actual rational model, on the same original space. -/
def fullActorModel {V A N : Type*} [AddCommGroup V] [Module ℚ V]
    [Group A] [Group N] (chiN : OrdinaryIrreducibleCharacter N)
    (R : Representation ℚ A V) (e : A ≃* chiN.automorphismStabilizer) :
    Representation ℚ chiN.automorphismStabilizer V := R.comp e.symm.toMonoidHom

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
/-- The original rational primitive range affords the prescribed covering
character on the full natural automorphism actor. -/
theorem original_twisted_full_actor_model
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
    ∃ e : Ambient phi ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      ∃ Y : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer,
        Y.field = ⊥ ∧
        Y.character = (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
          (fullActorModel chiN
            (E6TwistedOriginalRationalRangeR45.rationalExtension
              B phi phiB hB theta htheta carter representative scale hfixed hoperator u) e)).character ∧
        ∀ n, Y.character ⟨MulAut.conj n,
          chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n := by
  let R := E6TwistedOriginalRationalRangeR45.rationalExtension
    B phi phiB hB theta htheta carter representative scale hfixed hoperator u
  let Xi := E6TwistedOriginalRationalRangeR45.character
    B phi phiB hB theta htheta carter representative scale hfixed hoperator u hGeck
  have hXi (g : G) : Xi.character (SemidirectProduct.inl g) = chi.character g :=
    E6TwistedOriginalRationalRangeR45.character_inl
      B phi phiB hB theta htheta carter representative scale hfixed hoperator u hGeck chi hchi g
  have hQ : Xi.field = ⊥ := E6TwistedOriginalRationalRangeR45.character_field
    B phi phiB hB theta htheta carter representative scale hfixed hoperator u hGeck
  obtain ⟨rho, hrho⟩ := E6InvolutionOriginalRestrictionR44.actual_restriction
    S s hs series hpartition z hz hcentral htwist hmember
  let i : S →* Ambient phi := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hXrho (x : S) : Xi.character (i x) = rho.character x :=
    (hXi x).trans (congrFun hrho x).symm
  have hinflate (n : N) : chiN.character n = rho.character (pi n) :=
    (hchiN n).trans (congrFun hrho (pi n)).symm
  have hC (n : N) : MulAut.conj n ∈ chiN.automorphismStabilizer :=
    chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩
  obtain ⟨e, he, hSi, hinner⟩ := E6SameUpperFullActorR44.exists_full_actor
    pi hpi hker chiN rho hinflate i hi j hj hjsurj hconj lift hlift
    (Irr.ofOrdinary Xi) hXrho hC
  let Y := Xi.pullback e.symm.toMonoidHom e.symm.surjective
  refine ⟨e,he,Y,?_,?_,?_⟩
  · exact (Xi.pullback_field e.symm.toMonoidHom e.symm.surjective).trans hQ
  · funext a
    change Xi.character (e.symm a) =
      (IntegralReduction.baseChange (O := ℚ) (k := ℂ) R).character (e.symm a)
    exact congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character
      (E6TwistedOriginalRationalRangeR45.complexExtension
        B phi phiB hB theta htheta carter representative scale hfixed hoperator u)
      (E6TwistedOriginalRationalRangeR45.complexExtension_irreducible
        B phi phiB hB theta htheta carter representative scale hfixed hoperator u hGeck))
      (e.symm a)
  · intro n
    change Xi.character (e.symm (innerMap chiN.automorphismStabilizer hC n)) =
      chiN.character n
    rw [hinner]
    exact (hXrho (pi n)).trans (hinflate n).symm

end Feit.E6TwistedOriginalFullActorModelR46

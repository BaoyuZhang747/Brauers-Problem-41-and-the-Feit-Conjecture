import Feit.CategoricalSkewRadicalActionR8
import Feit.CyclicAutomorphismRepresentationR14
import Feit.F4ProductCycleR35

/-! The finite actor in the even-D skew construction is the literal
B1 semidirect cyclic subgroup of its field automorphism phi. Its quotient
generator power is proved to be one, so the categorical wrap is the identity
and the generator is a pure coordinate permutation. The positive Steinberg
endomorphism psi is kept separate. The full action preserves equal radical
copies without assuming psi preserves the radical.

The actual even-D B1, K and radical inclusion remain source instantiations;
this constructs their categorical product actor instead of assuming it. -/

noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits
namespace Feit.EvenDSplitSkewActorR43
universe v u
variable {Cat : Type u} [Category.{v} Cat] [HasFiniteLimits Cat]
  (G : Cat) {B1 : Type} [Group B1] (phi : MulAut B1)
  (K : B1 →* Aut G) (r : ℕ) (horder : orderOf phi = r + 1)
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicEndomorphismFixedR8 (product)

/-- Pull back the original B1 action through its literal normal embedding. -/
def embeddedAction : normal phi →* Aut G :=
  K.comp (normalEquiv phi).symm.toMonoidHom

include horder in
theorem quotient_generator_order :
    orderOf (QuotientGroup.mk' (normal phi) (generatorElement phi)) = r + 1 := by
  change orderOf (generator phi) = r + 1
  rw [generator_order, horder]

theorem wrap_identity :
    embeddedAction G phi K
      (CyclicQuotientActionExtension.powerElement (normal phi) (generatorElement phi)) = 1 := by
  rw [powerElement_eq_one, map_one]

/-- The actual full finite semidirect actor, built using its derived quotient
relations; no ambient product action is supplied. -/
def action : Ambient phi →* Aut (product G (r+1)) :=
  CategoricalSkewAmbientActionR8.ambientAction G (normal phi) (generatorElement phi)
    (embeddedAction G phi K) r (quotient_generator_order phi r horder) (generator_spans_top phi)

theorem generator_is_pure_cycle :
    action G phi K r horder (generatorElement phi) = F4ProductCycleR35.cycle G r := by
  unfold action
  rw [CategoricalSkewAmbientActionR8.ambient_generator, wrap_identity]
  rfl

theorem generator_period : (action G phi K r horder (generatorElement phi))^(r+1) = 1 := by
  rw [generator_is_pure_cycle]
  exact F4ProductCycleR35.cycle_period G r

/-- The original covariance with the positive endomorphism gives commutation
of the full product actor with Fhat; no inverse of psi is formed. -/
theorem commutes_positive_skew (psi : End G)
    (hpsi : ∀ b : B1, (K b).hom ≫ psi = psi ≫ (K (phi b)).hom)
    (b : Ambient phi) :
    (action G phi K r horder b).hom ≫
        SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G) psi (r+1) =
      SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G) psi (r+1) ≫
        (action G phi K r horder b).hom := by
  have hc : ∀ n : normal phi, (embeddedAction G phi K n).hom ≫ psi =
      psi ≫ (embeddedAction G phi K
        (conjugationAction (normal phi) (generatorElement phi) n)).hom := by
    intro n
    obtain ⟨x, rfl⟩ := (normalEquiv phi).surjective n
    change (K x).hom ≫ psi = psi ≫
      (embeddedAction G phi K
        (conjugationAction (normal phi) (SemidirectProduct.inr (generatorAut phi))
          (normalEquiv phi x))).hom
    rw [conjugation_generator]
    simpa only [embeddedAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hpsi x
  have h := CategoricalSkewAmbientCommutationR8.ambient_commutes G
    (normal phi) (generatorElement phi) (embeddedAction G phi K) r
    (quotient_generator_order phi r horder) (generator_spans_top phi) psi hc b
  rw [wrap_identity] at h
  exact h

/-- Constant radical copies are preserved by the constructed full finite
actor. Only the original B1 radical inclusion squares are required. -/
theorem preserves_equal_radical {U : Cat} (i : U ⟶ G)
    (s : B1 → Aut U) (hs : ∀ b, i ≫ (K b).hom = (s b).hom ≫ i)
    (b : Ambient phi) :
    action G phi K r horder b ∈
      SchemeAutomorphismNormalizerR8.normalizer
        (SkewEndomorphismNaturalityR8.productMap i (r+1)) := by
  let sn : normal phi → Aut U := fun n => s ((normalEquiv phi).symm n)
  have hsn : ∀ n : normal phi,
      i ≫ (embeddedAction G phi K n).hom = (sn n).hom ≫ i := by
    intro n
    exact hs ((normalEquiv phi).symm n)
  exact CategoricalSkewRadicalActionR8.ambient_normalizes i
    (normal phi) (generatorElement phi) (embeddedAction G phi K) sn hsn r
    (quotient_generator_order phi r horder) (generator_spans_top phi) b

end Feit.EvenDSplitSkewActorR43


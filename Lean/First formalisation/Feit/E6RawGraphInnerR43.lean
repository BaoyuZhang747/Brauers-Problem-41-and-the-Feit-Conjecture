import Feit.E6SeminormalCorrectionR43
import Feit.TypeA5GraphInnerR43

/-! Recover the actual graph inner action from its generator action on the
selected A5 component. The original Gamma is retained. No algebra graph map or
full-commutant inner-action conclusion is supplied as input. -/
noncomputable section
namespace Feit.E6RawGraphInnerR43
open Representation HeckeBlockCorrectionR14

variable {K G V A : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A →ₐ[K] IntertwiningMap rho rho)
  (q : K) (H : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] A)
  (T : Aˣ) (hT : T.val = H (TypeA5FullTwistProductR43.delta q))

include hT in
theorem acting_delta_conjugates (i : Fin 5) :
    (actingUnit rho alpha T).val * actionMap rho alpha (H (TypeA5FullTwistProductR43.simple q i)) *
      (actingUnit rho alpha T).inv =
        actionMap rho alpha (H (TypeA5FullTwistProductR43.simple q i.rev)) := by
  let E := (actionMap rho alpha).comp H
  have he := congrArg E (TypeA5GraphInnerR43.delta_mul_simple q i)
  simp only [map_mul] at he
  have hval : (actingUnit rho alpha T).val = E (TypeA5FullTwistProductR43.delta q) := by
    change actionMap rho alpha T.val = _
    rw [hT]
    rfl
  rw [← hval] at he
  change (actingUnit rho alpha T).val * E (TypeA5FullTwistProductR43.simple q i) *
    (actingUnit rho alpha T).inv = E (TypeA5FullTwistProductR43.simple q i.rev)
  rw [he, mul_assoc, (actingUnit rho alpha T).val_inv, mul_one]

variable (hH : Function.Surjective H) (Gamma : (Module.End K V)ˣ)
  (hGammaGenerators : ∀ i : Fin 5,
    Gamma.val * actionMap rho alpha (H (TypeA5FullTwistProductR43.simple q i)) * Gamma.inv =
      actionMap rho alpha (H (TypeA5FullTwistProductR43.simple q i.rev)))

include hT hH hGammaGenerators in
/-- Equality on the actual generators yields equality on this same component. -/
theorem inner_action (a : A) :
    Gamma.val * actionMap rho alpha a * Gamma.inv =
      (actingUnit rho alpha T).val * actionMap rho alpha a * (actingUnit rho alpha T).inv := by
  let E := (actionMap rho alpha).comp H
  let F : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Gamma).conjAlgEquiv K).toAlgHom
  let F' : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv (actingUnit rho alpha T)).conjAlgEquiv K).toAlgHom
  have heq : F.comp E = F'.comp E := by
    apply CoxeterHeckePresentationR2.hom_ext K (CoxeterMatrix.A 5) (fun _ => q)
    intro i
    change Gamma.val * actionMap rho alpha (H (TypeA5FullTwistProductR43.simple q i)) * Gamma.inv =
      (actingUnit rho alpha T).val * actionMap rho alpha (H (TypeA5FullTwistProductR43.simple q i)) *
        (actingUnit rho alpha T).inv
    exact (hGammaGenerators i).trans (acting_delta_conjugates rho alpha q H T hT i).symm
  obtain ⟨x, rfl⟩ := hH a
  exact congrArg (fun f : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] Module.End K V => f x) heq

end Feit.E6RawGraphInnerR43

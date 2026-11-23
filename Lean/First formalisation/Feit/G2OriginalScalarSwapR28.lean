import Feit.G2OriginalPrincipalInterfacesR28
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Trace

/-! The original exceptional flag operator exchanges the two scalar labels.
Its restriction between the literal rational ranges gives the character law;
injectivity of the original character dictionary determines exactly when the
exceptional automorphism fixes a scalar character. No inertia is an input. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.G2OriginalScalarSwapR28
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26
open Feit.G2PrincipalScalarExtensionR28

section Range
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (hq : 1 < q) (rho : Hecke q →ₐ[ℚ] Module.End ℚ V)
  (tau : Representation ℚ G V)
  (htau : ∀ g i, Commute (tau g) (rho (gen q i)))
  (Gamma : (Module.End ℚ V)ˣ)
  (hGamma : ∀ i : Fin 2, Gamma.val * rho (gen q i) =
    rho (gen q i.rev) * Gamma.val)

include hGamma in
theorem range_map (a b : Bool) :
    (ScalarSpace q hq rho a b).map Gamma.val = ScalarSpace q hq rho b a := by
  rw [← LinearMap.range_comp]
  change LinearMap.range (Gamma.val * rho (projector q hq a b)) = _
  rw [gamma_projector q hq rho Gamma hGamma]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (LinearMap.GeneralLinearGroup.toLinearEquiv Gamma).surjective)

def rangeSwap (a b : Bool) : ScalarSpace q hq rho a b ≃ₗ[ℚ] ScalarSpace q hq rho b a :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv Gamma).ofSubmodules _ _ (range_map q hq rho Gamma hGamma a b)

theorem rangeSwap_value (a b : Bool) (x : ScalarSpace q hq rho a b) :
    (rangeSwap q hq rho Gamma hGamma a b x).val = Gamma.val x.val := rfl

variable (phi : MulAut G)
  (hnormal : ∀ g, Gamma.val * tau g * Gamma.inv = tau (phi g))

include hnormal in
theorem rangeSwap_conjugate (a b : Bool) (g : G) :
    (rangeSwap q hq rho Gamma hGamma a b).conj (normalRepresentation q hq rho tau htau a b g) =
      normalRepresentation q hq rho tau htau b a (phi g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change Gamma.val (tau g (Gamma.inv x.val)) = tau (phi g) x.val
  exact LinearMap.congr_fun (hnormal g) x.val

include hGamma hnormal in
theorem rational_character_swap (a b : Bool) (g : G) :
    (normalRepresentation q hq rho tau htau a b).character g =
      (normalRepresentation q hq rho tau htau b a).character (phi g) := by
  change LinearMap.trace ℚ _ _ = LinearMap.trace ℚ _ _
  rw [← rangeSwap_conjugate q hq rho tau htau Gamma hGamma phi hnormal a b g]
  exact (LinearMap.trace_conj' _ _).symm
end Range

open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (R : PrimitiveRecognition sigma f hr D hq)

theorem original_character_swap (a b : Bool) (g : fixed sigma (2 * f)) :
    R.character (.inl (a, b)) g =
      R.character (.inl (b, a)) (automorphism sigma (2 * f) hr g) := by
  rw [← congrFun (R.scalar_character a b) g,
    ← congrFun (R.scalar_character b a) (automorphism sigma (2 * f) hr g)]
  change LinearMap.trace ℂ _ ((_ : Module.End ℚ _).baseChange ℂ) =
    LinearMap.trace ℂ _ ((_ : Module.End ℚ _).baseChange ℂ)
  rw [LinearMap.trace_baseChange, LinearMap.trace_baseChange]
  exact congrArg (algebraMap ℚ ℂ)
    (rational_character_swap ((3 : ℚ) ^ f) hq D.hecke
      (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
      (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D)
      (automorphism sigma (2 * f) hr) (exceptional_normal sigma f hr D) a b g)

theorem exceptional_fixed_iff (a b : Bool) :
    (∀ g : fixed sigma (2 * f),
      R.character (.inl (a, b)) (automorphism sigma (2 * f) hr g) =
        R.character (.inl (a, b)) g) ↔ a = b := by
  constructor
  · intro h
    have hc : R.character (.inl (b, a)) = R.character (.inl (a, b)) := by
      apply Irr.ext
      intro g
      exact (original_character_swap sigma f hr D hq R b a g).trans (h g)
    have hp := R.injective hc
    exact (congrArg Prod.snd (Sum.inl.inj hp))
  · rintro rfl g
    exact (original_character_swap sigma f hr D hq R a a g).symm

theorem square_fixed (a b : Bool) (g : fixed sigma (2 * f)) :
    R.character (.inl (a, b)) ((automorphism sigma (2 * f) hr ^ 2) g) =
      R.character (.inl (a, b)) g := by
  change R.character (.inl (a, b))
    (automorphism sigma (2 * f) hr (automorphism sigma (2 * f) hr g)) = _
  exact (original_character_swap sigma f hr D hq R b a
    (automorphism sigma (2 * f) hr g)).symm.trans
      (original_character_swap sigma f hr D hq R a b g).symm

end Feit.G2OriginalScalarSwapR28

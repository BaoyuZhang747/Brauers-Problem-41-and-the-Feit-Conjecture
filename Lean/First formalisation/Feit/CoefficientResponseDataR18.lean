import Feit.CoinducedSemilinearReturnR13
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A response record over the actual representations and value map. The record
supplies no witness or return law by itself; its fields must all be constructed.
Keeping its carriers abstract avoids repeating a finite-model construction in
each generated constructor and projection. -/
noncomputable section
namespace Feit.CoefficientResponseDataR18

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K H Q G V W : Type*} [Field K] [Group H] [Group Q] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup H) [N.Normal]
  (Ξ : Representation K H V) (E : Representation K Q W)
  (value : W → G → V) (line : (H ⧸ N →* Kˣ) → Q → Kˣ)

structure Response (γ : K ≃+* K) where
  nu : H ⧸ N →* Kˣ
  A : V ≃ₛₗ[RingHomClass.toRingHom γ] V
  AC : W ≃ₛₗ[RingHomClass.toRingHom γ] W
  source_return : ∀ h x,
    A (Ξ h x) = (nu (QuotientGroup.mk' N h) : K) • Ξ h (A x)
  pointwise_value : ∀ f : W,
    value (AC f) = CoinducedSemilinearReturnR13.pointwise (H := G) γ A (value f)
  ambient_return : ∀ g f,
    AC (E g f) = (line nu g : K) • E g (AC f)

end Feit.CoefficientResponseDataR18

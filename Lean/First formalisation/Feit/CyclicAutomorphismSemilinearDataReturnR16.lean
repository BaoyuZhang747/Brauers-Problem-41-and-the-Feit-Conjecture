import Feit.CyclicAutomorphismSemilinearReturnR16

/-! An already chosen ambient representation inherits the returns of its
actual subgroup action and generator operator. All rewriting occurs with
abstract coefficient and carrier types; the same R and quotient line remain. -/
noncomputable section
namespace Feit.CyclicAutomorphismSemilinearDataReturnR16
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (φ : MulAut G) (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

theorem return_of_data (S : V ≃ₛₗ[σ.toRingHom] V)
    (ν : Ambient φ ⧸ normal φ →* Kˣ) (R : Representation K (Ambient φ) V)
    (ρ : Representation K G V) (D : Module.End K V)
    (hE : ∀ g, R (SemidirectProduct.inl g) = ρ g)
    (hgen : R (generatorElement φ) = D)
    (hρ : ∀ g x, S (ρ g x) = ρ g (S x))
    (hD : ∀ x, S (D x) = (ν (QuotientGroup.mk' (normal φ) (generatorElement φ)) : K) • D (S x))
    (g : Ambient φ) (x : V) :
    S (R g x) = (ν (QuotientGroup.mk' (normal φ) g) : K) • R g (S x) := by
  apply CyclicAutomorphismSemilinearReturnR16.return_of_inl_generator φ σ S ν R _ _ g x
  · intro a y
    rw [hE]
    exact hρ a y
  · intro y
    rw [hgen]
    exact hD y

end Feit.CyclicAutomorphismSemilinearDataReturnR16

import Feit.CyclicAutomorphismRepresentationR14

/-! A semilinear return on the literal automorphism ambient is determined by
its actual inl and generator values. The representation and quotient line are
arbitrary but fixed; neither is reconstructed. -/
noncomputable section
namespace Feit.CyclicAutomorphismSemilinearReturnR16
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (φ : MulAut G) (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

theorem return_of_inl_generator (S : V ≃ₛₗ[σ.toRingHom] V)
    (ν : Ambient φ ⧸ normal φ →* Kˣ) (R : Representation K (Ambient φ) V)
    (hN : ∀ g x, S (R (SemidirectProduct.inl g) x) = R (SemidirectProduct.inl g) (S x))
    (ha : ∀ x, S (R (generatorElement φ) x) =
      (ν (QuotientGroup.mk' (normal φ) (generatorElement φ)) : K) • R (generatorElement φ) (S x))
    (g : Ambient φ) (x : V) :
    S (R g x) = (ν (QuotientGroup.mk' (normal φ) g) : K) • R g (S x) := by
  apply PrescribedCyclicRepresentationR14.semilinear_return_of_generator
    (normal φ) (generatorElement φ) (generator_spans_top φ) σ S ν R _ ha g x
  intro n y
  obtain ⟨a, rfl⟩ := (normalEquiv φ).surjective n
  exact hN a y

end Feit.CyclicAutomorphismSemilinearReturnR16

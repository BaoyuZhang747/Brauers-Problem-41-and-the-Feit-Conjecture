import Feit.StandardLinearAutomorphismsR3

/-! Every actual field automorphism fixes the given prime-field algebra
map. Thus the concrete coefficient generators include all field
automorphisms, with no separate canonical-embedding assumption. -/

noncomputable section
namespace Feit.StandardLinearFieldGeneratorsR3

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K]

theorem fixes_primeField (σ : K ≃+* K) (x : ZMod p) :
    σ (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x := by
  have h := ZMod.natCast_zmod_val x
  calc
    σ (algebraMap (ZMod p) K x) = σ (algebraMap (ZMod p) K (x.val : ZMod p)) := by rw [h]
    _ = algebraMap (ZMod p) K (x.val : ZMod p) := by simp only [map_natCast]
    _ = algebraMap (ZMod p) K x := by rw [h]

def primeFieldEquiv (σ : K ≃+* K) : K ≃ₐ[ZMod p] K :=
  AlgEquiv.ofRingEquiv (fixes_primeField p K σ)

@[simp] theorem primeFieldEquiv_toRingEquiv (σ : K ≃+* K) :
    (primeFieldEquiv p K σ).toRingEquiv = σ := rfl

theorem ringCoefficients_mem (n : Type) [Fintype n] [DecidableEq n] (σ : K ≃+* K) :
    LinearCoefficientAutomorphismsR3.specialLinear (n := n) σ ∈
      StandardLinearAutomorphismsR3.generated K n p :=
  StandardLinearAutomorphismsR3.coefficients_mem K n p (primeFieldEquiv p K σ)

end Feit.StandardLinearFieldGeneratorsR3

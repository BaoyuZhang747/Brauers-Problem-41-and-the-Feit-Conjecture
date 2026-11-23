import Feit.ConductorWidthHeisParity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual Weyl operators form a basis of the full endomorphism algebra.
The proof extracts coefficients using the already known Heisenberg traces.
No completeness or matrix-basis hypothesis is supplied by a caller. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.ConductorWidthWeil

variable {F E V : Type*} [Field F] [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : E →ₗ[F] E →ₗ[F] F) (halt : ∀ v, B v v = 0)
  (ψ : AddChar F ℂ) (W : E → Module.End ℂ V)
  (hW : ∀ v w, W v * W w = ψ ((2 : F)⁻¹ * B v w) • W (v + w))
  (d : ℕ) (hd : 0 < d)
  (htrace : ∀ v, LinearMap.trace ℂ V (W v) = if v = 0 then (d : ℂ) else 0)

include halt hW hd htrace

theorem weyl_trace_pair (w v : E) :
    LinearMap.trace ℂ V (W (-w) * W v) = if v = w then (d : ℂ) else 0 := by
  rw [hW, map_smul, htrace]
  by_cases hv : v = w
  · subst v
    simp [halt]
  · have hn : -w + v ≠ 0 := by
      intro he
      apply hv
      calc
        v = w + (-w + v) := by abel
        _ = w := by rw [he, add_zero]
    simp [hv, hn]

theorem weyl_linearIndependent : LinearIndependent ℂ W := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc w
  have ht := congrArg (fun T : Module.End ℂ V => LinearMap.trace ℂ V (W (-w) * T)) hc
  rw [Finset.mul_sum] at ht
  simp only [mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    weyl_trace_pair B halt ψ W hW d hd htrace] at ht
  have hcw : c w * (d : ℂ) = 0 := by simpa using ht
  exact (mul_eq_zero.mp hcw).resolve_right (Nat.cast_ne_zero.mpr hd.ne')

def weylBasis (hcard : Fintype.card E = d ^ 2) (hdim : Module.finrank ℂ V = d) :
    Module.Basis E ℂ (Module.End ℂ V) :=
  basisOfLinearIndependentOfCardEqFinrank'
    W (weyl_linearIndependent B halt ψ W hW d hd htrace) (by
      rw [Module.finrank_linearMap, hdim, ← pow_two]
      exact hcard)

@[simp] theorem weylBasis_apply (hcard : Fintype.card E = d ^ 2)
    (hdim : Module.finrank ℂ V = d) (v : E) :
    weylBasis B halt ψ W hW d hd htrace hcard hdim v = W v := by
  simp [weylBasis]

end Feit.ConductorWidthWeil

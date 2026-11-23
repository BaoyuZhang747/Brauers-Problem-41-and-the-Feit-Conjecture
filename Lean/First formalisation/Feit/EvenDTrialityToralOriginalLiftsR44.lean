import Feit.EvenDTrialityToralLatticeBindingR44
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Function.Iterate

/-! The regular-toral O13 relations on the original dual parameter.
E is the extended root-operator group, pi its projection modulo the Weyl
group, and F the positive field map on parameters. The published root/torus
dictionary supplies Weyl-stabilizer triviality of this same regular parameter
and commutation with the pinned root operators. F is only an injective map;
it is never made an automorphism of the original algebraic group scheme.

The original correcting Weyl elements v,w and graph lift gamma are retained.
Their cube, commuting and power relations are deductions, not assumptions.
The characteristic-two pinned lift then transports these root relations;
its exact original scheme realization and full outer-complement coordinates
remain separate applications. -/

set_option Elab.async false
namespace Feit.EvenDTrialityToralOriginalLiftsR44

variable {E Q P : Type*} [Group E] [Group Q] [MulAction E P]
  (pi : E →* Q) (t : P) (F : P → P)
  (hF : Function.Injective F)
  (hcov : ∀ (g : E) (x : P), F (g • x) = g • F x)
  (hregular : ∀ g, pi g = 1 → g • t = t → g = 1)

include hcov in
theorem iterate_covariance (g : E) (n : ℕ) (x : P) :
    F^[n] (g • x) = g • F^[n] x := by
  induction n with
  | zero => rfl
  | succ n hn =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hn, hcov]

include hF hcov hregular in
/-- Regularity persists along the same positive field iterates. -/
theorem iterate_regular (n : ℕ) (g : E) (hg : pi g = 1)
    (hfix : g • F^[n] t = F^[n] t) : g = 1 := by
  apply hregular g hg
  apply hF.iterate n
  rw [iterate_covariance F hcov, hfix]

include hF hcov hregular in
/-- Same outer coordinate and same image of the original field-iterated
parameter force the literal correcting operators to agree. -/
theorem correction_unique (n : ℕ) (g h : E) (hpi : pi g = pi h)
    (hpoint : g • F^[n] t = h • F^[n] t) : g = h := by
  have he : h⁻¹*g=1 := iterate_regular pi t F hF hcov hregular n (h⁻¹*g)
    (by simp only [map_mul, map_inv, hpi, inv_mul_cancel]) (by
      rw [mul_smul, hpoint, inv_smul_smul])
  exact (inv_mul_eq_one.mp he).symm

include hcov in
theorem correcting_power (v : E) (hv : v • F t = t) (n : ℕ) :
    v^n • F^[n] t = t := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [pow_succ, mul_smul, Function.iterate_succ_apply]
      rw [← iterate_covariance F hcov v n (F t), hv, hn]

include hF hcov hregular in
/-- The three original O13 root relations in the regular-toral branch.
Only graph/field projections and literal parameter correction equations
are input; none of the desired relations is assumed. -/
theorem original_relations (gamma v w : E) (r : ℕ)
    (hgamma : gamma • t = t) (hgraph : (pi gamma)^3=1)
    (hvW : pi v=1) (hwW : pi w=1)
    (hv : v • F t=t) (hw : w • F^[r] t=t) :
    gamma^3=1 ∧ gamma*v=v*gamma ∧ v^r=w := by
  have hcube : gamma^3=1 := by
    apply hregular (gamma^3)
    · simpa only [map_pow] using hgraph
    · rw [pow_succ, mul_smul, hgamma, pow_succ, mul_smul, hgamma,
        pow_succ, mul_smul, hgamma]
      simp
  have hcomm : gamma*v=v*gamma := by
    apply correction_unique pi t F hF hcov hregular 1
    · simp only [map_mul, hvW, mul_one, one_mul]
    · simp only [Function.iterate_one, mul_smul]
      rw [hv, hgamma, ← hcov, hgamma, hv]
  have hpower : v^r=w := by
    apply correction_unique pi t F hF hcov hregular r
    · simp only [map_pow, hvW, one_pow, hwW]
    · rw [correcting_power t F hcov v hv r, hw]
  exact ⟨hcube,hcomm,hpower⟩

end Feit.EvenDTrialityToralOriginalLiftsR44

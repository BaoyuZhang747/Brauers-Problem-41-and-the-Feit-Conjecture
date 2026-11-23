import Feit.FinitePermutationCycleProductR7
import Feit.SourcePermutationCyclePairingR7

/-! Actual SAME-psi cycle pairings are unchanged by a common rational
scalar in the dual tuple when the primal tuple has determinant one.
The scalar factor is the actual degree-one character on the product of
cycle norms, whose underlying unit is the literal total determinant.
No toral evaluation or DL input is used. Signed Q includes the unitary case. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.SourceCycleScalarInvarianceR7
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 ScalarTorusNormDivisorsR3
open SourcePermutationCyclePairingR7 BoundedPermutationOrbitsR3

variable (I : Type*) [Fintype I] (v : Equiv.Perm I) (Q : ℤ)
  (L : Type*) [Field L] (φ : MulAut Lˣ) (hφ : ∀ x, φ x = x ^ Q)

local instance orbitFintype : Fintype (Orbits v) := Fintype.ofFinite _

include hφ in
theorem fixed_scalar_power (c : fixedTorus φ 1) : c.val ^ Q = c.val := by
  have hc : φ c.val = c.val := by
    have hx := c.property
    change φ^[1] c.val = c.val at hx
    simpa only [Function.iterate_one] using hx
  rw [hφ] at hc
  exact hc

include hφ in
theorem scalar_tuple_fixed (c : fixedTorus φ 1) (s : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (i : I) :
    (c.val * s (v i)) ^ Q = c.val * s i := by
  rw [mul_zpow, fixed_scalar_power Q L φ hφ c, hs]

theorem norm_primalPoint (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q)
    (r : ℕ) (i : I) (hr : v^[r] i = i) :
    (normTo φ r 1 (one_dvd r) (primalPoint I v Q L φ hφ u hu r i hr)).val =
      ∏ j ∈ Finset.range r, u (v^[j] i) := by
  change normProduct (φ ^ 1) (r / 1) (u i) = _
  simp only [pow_one, Nat.div_one, normProduct]
  apply Finset.prod_congr rfl
  intro j _
  rw [ScalarTorusNormR3.aut_pow_zpow φ Q hφ, forward_power I Lˣ v Q u hu]

def cycleNormProduct (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q) : fixedTorus φ 1 :=
  ∏ o : Orbits v, normTo φ (Function.minimalPeriod v o.out) 1
    (one_dvd _) (primalPoint I v Q L φ hφ u hu
      (Function.minimalPeriod v o.out) o.out Function.iterate_minimalPeriod)

theorem cycleNormProduct_value (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q) :
    (cycleNormProduct I v Q L φ hφ u hu).val = ∏ i, u i := by
  change (fixedTorus φ 1).subtype (∏ o : Orbits v, normTo φ (Function.minimalPeriod v o.out) 1
    (one_dvd _) (primalPoint I v Q L φ hφ u hu
      (Function.minimalPeriod v o.out) o.out Function.iterate_minimalPeriod)) = _
  rw [map_prod]
  change (∏ o : Orbits v, (normTo φ (Function.minimalPeriod v o.out) 1
    (one_dvd _) (primalPoint I v Q L φ hφ u hu
      (Function.minimalPeriod v o.out) o.out Function.iterate_minimalPeriod)).val) = _
  simp_rw [norm_primalPoint I v Q L φ hφ]
  exact FinitePermutationCycleProductR7.prod_cycles I v Lˣ u

theorem cycleNormProduct_eq_one (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q)
    (hdet : (∏ i, u i) = 1) : cycleNormProduct I v Q L φ hφ u hu = 1 := by
  apply Subtype.ext
  exact (cycleNormProduct_value I v Q L φ hφ u hu).trans hdet

theorem dualPoint_mul_scalar (c : fixedTorus φ 1) (s : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (r : ℕ) (i : I) (hr : v^[r] i = i) :
    dualPoint I v Q L φ hφ (fun j => c.val * s j)
      (scalar_tuple_fixed I v Q L φ hφ c s hs) r i hr =
      DivisorTorusPairingR4.inclusion φ 1 r (one_dvd r) c *
        dualPoint I v Q L φ hφ s hs r i hr := Subtype.ext rfl

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) (hQ : (Q : L) = 0)

def cycleProduct (s : I → Lˣ) (hs : ∀ i, s (v i) ^ Q = s i)
    (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q) : ℂˣ :=
  ∏ o : Orbits v, SourceScalarTorusPairingR4.pairing L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ
    (Function.minimalPeriod v o.out)
    (FinitePermutationCycleProductR7.minimalPeriod_pos I v o)
    (dualPoint I v Q L φ hφ s hs (Function.minimalPeriod v o.out)
      o.out Function.iterate_minimalPeriod)
    (primalPoint I v Q L φ hφ u hu (Function.minimalPeriod v o.out)
      o.out Function.iterate_minimalPeriod)

theorem pairing_mul_scalar (c : fixedTorus φ 1) (s : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q)
    (r : ℕ) (hrpos : 0 < r) (i : I) (hr : v^[r] i = i) :
    SourceScalarTorusPairingR4.pairing L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ r hrpos
      (dualPoint I v Q L φ hφ (fun j => c.val * s j)
        (scalar_tuple_fixed I v Q L φ hφ c s hs) r i hr)
      (primalPoint I v Q L φ hφ u hu r i hr) =
    SourceScalarTorusPairingR4.pairing L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ 1 Nat.one_pos c
      (normTo φ r 1 (one_dvd r) (primalPoint I v Q L φ hφ u hu r i hr)) *
    SourceScalarTorusPairingR4.pairing L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ r hrpos
      (dualPoint I v Q L φ hφ s hs r i hr) (primalPoint I v Q L φ hφ u hu r i hr) := by
  rw [dualPoint_mul_scalar I v Q L φ hφ, map_mul, MonoidHom.mul_apply,
    SourceScalarTorusPairingR4.norm_compat L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ
      r 1 hrpos Nat.one_pos (one_dvd r) c]
  rfl

theorem cycleProduct_mul_scalar (c : fixedTorus φ 1) (s : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q) :
    cycleProduct I v Q L φ hφ F p ψ hQ (fun i => c.val * s i)
      (scalar_tuple_fixed I v Q L φ hφ c s hs) u hu =
      SourceScalarTorusPairingR4.pairing L p
        (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ 1 Nat.one_pos c
        (cycleNormProduct I v Q L φ hφ u hu) *
          cycleProduct I v Q L φ hφ F p ψ hQ s hs u hu := by
  calc
    _ = ∏ o : Orbits v,
        SourceScalarTorusPairingR4.pairing L p
          (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ 1 Nat.one_pos c
          (normTo φ (Function.minimalPeriod v o.out) 1 (one_dvd _)
            (primalPoint I v Q L φ hφ u hu (Function.minimalPeriod v o.out)
              o.out Function.iterate_minimalPeriod)) *
        SourceScalarTorusPairingR4.pairing L p
          (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ
          (Function.minimalPeriod v o.out)
          (FinitePermutationCycleProductR7.minimalPeriod_pos I v o)
          (dualPoint I v Q L φ hφ s hs (Function.minimalPeriod v o.out)
            o.out Function.iterate_minimalPeriod)
          (primalPoint I v Q L φ hφ u hu (Function.minimalPeriod v o.out)
            o.out Function.iterate_minimalPeriod) := by
      unfold cycleProduct
      apply Finset.prod_congr rfl
      intro o _
      exact pairing_mul_scalar I v Q L φ hφ F p ψ hQ c s hs u hu
        (Function.minimalPeriod v o.out)
        (FinitePermutationCycleProductR7.minimalPeriod_pos I v o)
        o.out Function.iterate_minimalPeriod
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← map_prod]
      rfl

theorem cycleProduct_scalar_invariant (c : fixedTorus φ 1) (s : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q)
    (hdet : (∏ i, u i) = 1) :
    cycleProduct I v Q L φ hφ F p ψ hQ (fun i => c.val * s i)
      (scalar_tuple_fixed I v Q L φ hφ c s hs) u hu =
        cycleProduct I v Q L φ hφ F p ψ hQ s hs u hu := by
  rw [cycleProduct_mul_scalar I v Q L φ hφ F p ψ hQ,
    cycleNormProduct_eq_one I v Q L φ hφ u hu hdet, map_one, one_mul]

end Feit.SourceCycleScalarInvarianceR7

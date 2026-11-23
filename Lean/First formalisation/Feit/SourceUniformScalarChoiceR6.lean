import Feit.SourceFiniteFieldConventionR5

/-! The actual scalar required in the uniform source value calculation.
The same source-psi convention already constructs a generator of the
degree-one fixed torus. Its indicated power has exact order gcd(k,|Q-1|)
and is k-torsion. Both signed Frobenius cases and characteristic two are
included. No character value, selected constituent or field identity is
supplied as an input or inferred here. -/

noncomputable section
namespace Feit.SourceUniformScalarChoiceR6
open FiniteTorusCharacterFourierR3 SourceScalarTorusConventionR4

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

include F p ψ hφ hQ in
theorem exists_gcd_scalar (k : ℕ) :
    ∃ c : fixedTorus φ 1,
      orderOf c.val = Nat.gcd k (Q - 1).natAbs ∧ c.val ^ k = 1 := by
  let g := generator L p (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
    φ Q hφ hQ 1 Nat.one_pos
  have hg : orderOf g = (Q - 1).natAbs := by
    simpa only [pow_one] using
      generator_order L p (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
        φ Q hφ hQ 1 Nat.one_pos
  have hN : 0 < (Q - 1).natAbs := by
    simpa only [pow_one] using order_pos L Q hQ 1 Nat.one_pos
  let h := Nat.gcd k (Q - 1).natAbs
  have hd : h ∣ orderOf g := by
    rw [hg]
    exact Nat.gcd_dvd_right _ _
  let c := g ^ (orderOf g / h)
  have hc : orderOf c = h :=
    orderOf_pow_orderOf_div (by rw [hg]; exact hN.ne') hd
  have hval : orderOf c.val = h :=
    (orderOf_injective (fixedTorus φ 1).subtype Subtype.val_injective c).trans hc
  refine ⟨c, hval, ?_⟩
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hval]
  exact Nat.gcd_dvd_left _ _

end Feit.SourceUniformScalarChoiceR6

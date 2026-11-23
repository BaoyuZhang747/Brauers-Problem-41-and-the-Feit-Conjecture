import Feit.LinearGraphFieldWordsR6
import Feit.UnitaryNoGraphOrderR6


/-! Exact powers in the formal graph/nonnegative-field-iteration word monoid.
The second coordinate records iterations without reducing modulo f. These
identities do not claim the resulting endomorphism is a Steinberg map. -/
noncomputable section
namespace Feit.FormalGraphFieldPowersR6

abbrev Words := Multiplicative (ZMod 2) × Multiplicative ℕ

def word (d k : ℕ) : Words :=
  (Multiplicative.ofAdd (d:ZMod 2),Multiplicative.ofAdd k)

theorem word_power (d k r : ℕ) : word d k^r=word (d*r) (k*r) := by
  apply Prod.ext
  · change (Multiplicative.ofAdd (d:ZMod 2))^r=Multiplicative.ofAdd ((d*r:ℕ):ZMod 2)
    simp only [←ofAdd_nsmul,nsmul_eq_mul,Nat.cast_mul,mul_comm]
  · change (Multiplicative.ofAdd k)^r=Multiplicative.ofAdd (k*r)
    simp only [←ofAdd_nsmul,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

theorem linear_power (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f) :
    word d k^r=word 0 f := by
  rw [word_power,hkr]
  apply Prod.ext
  · change Multiplicative.ofAdd ((d*r:ℕ):ZMod 2)=Multiplicative.ofAdd (0:ZMod 2)
    have hp : (Multiplicative.ofAdd (1:ZMod 2))^(d*r)=1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [LinearGraphFieldWordsR6.cyclic_order]
      exact he.two_dvd
    simpa only [←ofAdd_nsmul,nsmul_eq_mul,mul_one,ofAdd_zero] using hp
  · rfl

theorem unitary_power (k r f : ℕ) (hr : Odd r) (hkr : k*r=f) :
    word 1 k^r=word 1 f := by
  rw [word_power,one_mul,hkr]
  apply Prod.ext
  · change Multiplicative.ofAdd (r:ZMod 2)=Multiplicative.ofAdd (1:ZMod 2)
    have htwo : (Multiplicative.ofAdd (1:ZMod 2))^2=1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [LinearGraphFieldWordsR6.cyclic_order]
    have hp : (Multiplicative.ofAdd (1:ZMod 2))^r=Multiplicative.ofAdd (1:ZMod 2) := by
      obtain ⟨s,hs⟩ := hr
      rw [hs,pow_add,pow_mul,htwo,one_pow,pow_one,one_mul]
    simpa only [←ofAdd_nsmul,nsmul_eq_mul,mul_one,ofAdd_zero] using hp
  · rfl

theorem unitary_finite_restriction (f d k : ℕ) :
    UnitaryNoGraphOrderR6.graph f^d*UnitaryNoGraphOrderR6.field f^k=
      UnitaryNoGraphOrderR6.field f^(f*d+k) := by
  rw [UnitaryNoGraphOrderR6.graph,←pow_mul,←pow_add]

end Feit.FormalGraphFieldPowersR6
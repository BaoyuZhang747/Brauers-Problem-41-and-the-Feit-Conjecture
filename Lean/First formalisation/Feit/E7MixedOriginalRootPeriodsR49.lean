import Feit.CyclotomicStandardRoots
import Feit.CyclicComplexPairingR3
import Mathlib.Algebra.Ring.GeomSum

/-! The literal roots in the mixed E7 construction: eta has exponent
2(p-1), eta^(p-1)=-1, and the canonical omega has the prescribed
nonsplit power. The even field-degree torus period is proved arithmetically.
All primitive roots and their general power relation are reused. -/
noncomputable section
namespace Feit.E7MixedOriginalRootPeriodsR49
open CyclicComplexPairingR3 CanonicalCyclicExtension

theorem even_field_period (p f : ℕ) (hp : Odd p) (hf : 2∣f) :
    2*(p-1)∣p^f-1 := by
  obtain ⟨r,hr⟩ := hp
  have hpred : p-1=2*r := by omega
  have hsquare : p^2=2*(p-1)*(r+1)+1 := by rw [hpred,hr];ring
  have hd : 2*(p-1)∣p^2-1 := ⟨r+1,by omega⟩
  obtain ⟨k,rfl⟩ := hf
  apply hd.trans
  rw [pow_mul]
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p^2) 1 k

theorem eta_negative (p : ℕ) (hp : 1<p) :
    complexRoot (2*(p-1)) ^ (p-1) = (-1 : ℂˣ) := by
  have hn : 0<2*(p-1) := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hp)
  have hprim : IsPrimitiveRoot (complexRoot (2*(p-1)) : ℂ) (2*(p-1)) :=
    IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive _ (Nat.ne_of_gt hn))
  apply Units.ext
  exact (IsPrimitiveRoot.pow hn hprim (Nat.mul_comm 2 (p-1))).eq_neg_one_of_two_right

theorem eta_period (p : ℕ) (hp : 1<p) (n : ℕ) (hn : 2*(p-1)∣n) :
    complexRoot (2*(p-1))^n=1 := by
  obtain ⟨k,rfl⟩ := hn
  have hpos : 0<2*(p-1) := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hp)
  rw [pow_mul,(complexRoot_primitive _ (Nat.ne_of_gt hpos)).pow_eq_one,one_pow]

theorem phase_power (B F m j : ℕ) [NeZero B] [NeZero F] :
    (complexRoot (B*F)^j)^(F*m)=complexRoot B^(m*j) := by
  apply Units.ext
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (primitiveRoot_mul_power_relation B F m j)

#check even_field_period
#check eta_negative
#check eta_period
#check phase_power
end Feit.E7MixedOriginalRootPeriodsR49

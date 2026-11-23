import Feit.MatrixPrimeFrobeniusR6
import Feit.NoPureGraphWordRealizationR6

/-! The no-pure-graph word roots as actual matrix automorphisms. Root powers
are conclusions, and entries retain the literal p-power and inverse transpose. -/
noncomputable section
namespace Feit.MatrixGraphFrobeniusRootsR6
open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

def linearRoot (d k : ℕ) : MulAut (Matrix I I L)ˣ :=
  inverseTranspose^d*coefficientFrobenius I L p k

def unitaryRoot (k : ℕ) : MulAut (Matrix I I L)ˣ :=
  inverseTranspose*coefficientFrobenius I L p k

theorem linearRoot_power (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f) :
    (linearRoot I L p d k)^r=coefficientFrobenius I L p f := by
  unfold linearRoot
  rw [←prime_power I L p k,←prime_power I L p f]
  exact NoPureGraphWordRealizationR6.linear_iteration inverseTranspose
    (coefficientFrobenius I L p 1) (graph_square I L) (graph_commute I L p 1)
    d k r f he hkr

theorem unitaryRoot_power (k r f : ℕ) (hr : Odd r) (hkr : k*r=f) :
    (unitaryRoot I L p k)^r=unitaryRoot I L p f := by
  unfold unitaryRoot
  rw [←prime_power I L p k,←prime_power I L p f]
  exact NoPureGraphWordRealizationR6.unitary_iteration inverseTranspose
    (coefficientFrobenius I L p 1) (graph_square I L) (graph_commute I L p 1)
    k r f hr hkr

theorem linearRoot_zero_value (k : ℕ) (g : (Matrix I I L)ˣ) (i j : I) :
    (linearRoot I L p 0 k g).val i j=g.val i j^(p^k) := by
  simp only [linearRoot,pow_zero,one_mul]
  exact coefficient_value I L p k g i j

theorem linearRoot_one_value (k : ℕ) (g : (Matrix I I L)ˣ) (i j : I) :
    (linearRoot I L p 1 k g).val i j=g.inv j i^(p^k) := by
  simp only [linearRoot,pow_one]
  exact graph_coefficient_value I L p k g i j

theorem linearRoot_value (d k : ℕ) (hd : d≤1) (g : (Matrix I I L)ˣ) (i j : I) :
    (linearRoot I L p d k g).val i j=
      if d=0 then g.val i j^(p^k) else g.inv j i^(p^k) := by
  have hcases : d=0 ∨ d=1 := by omega
  rcases hcases with rfl | rfl
  · simpa only [ite_true] using linearRoot_zero_value I L p k g i j
  · simpa only [Nat.one_ne_zero,ite_false] using linearRoot_one_value I L p k g i j

theorem unitaryRoot_value (k : ℕ) (g : (Matrix I I L)ˣ) (i j : I) :
    (unitaryRoot I L p k g).val i j=g.inv j i^(p^k) := rfl

theorem linearRoot_power_value (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f)
    (g : (Matrix I I L)ˣ) (i j : I) :
    (((linearRoot I L p d k)^r) g).val i j=g.val i j^(p^f) := by
  rw [linearRoot_power I L p d k r f he hkr]
  exact coefficient_value I L p f g i j

theorem unitaryRoot_power_value (k r f : ℕ) (hr : Odd r) (hkr : k*r=f)
    (g : (Matrix I I L)ˣ) (i j : I) :
    (((unitaryRoot I L p k)^r) g).val i j=g.inv j i^(p^f) := by
  rw [unitaryRoot_power I L p k r f hr hkr]
  exact unitaryRoot_value I L p f g i j

theorem linear_from_subgroup (f : ℕ) (hf : 0<f)
    (E : Subgroup (LinearGraphFieldWordsR6.Outer f)) (hno : LinearGraphFieldWordsR6.graph f∉E) :
    ∃ d k r : ℕ, d≤1 ∧ 0<k ∧ 0<r ∧ k∣f ∧ r=f/k ∧
      E=Subgroup.zpowers (LinearGraphFieldWordsR6.word f d k) ∧
      (linearRoot I L p d k)^r=coefficientFrobenius I L p f := by
  obtain ⟨d,k,r,hd,hk,hr,hkd,hfr,hkr,hE,_,he,_⟩ :=
    NoPureGraphWordRealizationR6.linear_generator f hf E hno
  exact ⟨d,k,r,hd,hk,hr,hkd,hfr,hE,linearRoot_power I L p d k r f he hkr⟩

theorem unitary_from_subgroup (f : ℕ) (hf : 0<f)
    (E : Subgroup (UnitaryNoGraphOrderR6.Outer f)) (hno : UnitaryNoGraphOrderR6.graph f∉E) :
    ∃ k r : ℕ, 0<k ∧ 0<r ∧ Odd r ∧ r∣f ∧ k=f/r ∧
      E=Subgroup.zpowers (UnitaryNoGraphOrderR6.field f^(k*(r+1))) ∧
      (unitaryRoot I L p k)^r=unitaryRoot I L p f := by
  obtain ⟨k,r,hk,hr,ho,hrd,hkfr,hkr,hE,_,_,_⟩ :=
    NoPureGraphWordRealizationR6.unitary_generator f hf E hno
  exact ⟨k,r,hk,hr,ho,hrd,hkfr,hE,unitaryRoot_power I L p k r f ho hkr⟩

end Feit.MatrixGraphFrobeniusRootsR6
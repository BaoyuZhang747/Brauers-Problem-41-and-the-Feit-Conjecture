import Feit.FiniteModelSteinbergRootR12
import Feit.CyclicAutomorphismAmbient
import Mathlib.Tactic.Ring

/-! Original triality T2 bare root, manuscript Step 2 (N1 in the retained
same-object map). For the actual twisted Frobenius F=tau*Fp^f, choose the
positive root tau^b*Fp^d where f=d*m and b*m=3*c+1. The scheme formula
uses only positive powers. On the same finite group tau=(phi^f)^-1;
its resulting root has exact order m from the published order(phi)=3*f.
No exact root/order or complement conclusion is an input. These are the
specific arithmetic deductions used before the retained Lang correction.
The actual pinned graph/Frobenius and fixed-point dictionaries remain
source interpretations, not a new theorem about arbitrary Lie groups. -/
set_option Elab.async false
namespace Feit.TrialityCoprimeOriginalBareRootR45

/-- The positive triality exponent is 1 or 2, including m=1. -/
theorem positive_exponents (m : ℕ) (hm : 0<m) (hthree : ¬3∣m) :
    ∃ b c : ℕ, (b=1 ∨ b=2) ∧ b*m=3*c+1 := by
  have hr : m%3=1 ∨ m%3=2 := by omega
  rcases hr with h | h
  · refine ⟨1,m/3,Or.inl rfl,?_⟩
    omega
  · refine ⟨2,2*(m/3)+1,Or.inr rfl,?_⟩
    omega

/-- The same Bezout equality gives the finite exponent coprime to m. -/
theorem correction_coprime (b c m : ℕ) (hbm : b*m=3*c+1) :
    c.Coprime m := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd c m ∣ b*m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right c m) b
  rw [hbm] at h1
  exact (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left c m) 3)).mpr (by simpa only [Nat.add_comm] using h1)

/-- In the application this is an equality of the original scheme
endomorphisms; no inverse Frobenius occurs. -/
theorem positive_root_power {M : Type*} [Monoid M]
    (tau phi : M) (hcomm : Commute tau phi) (hcube : tau^3=1)
    (b c d m f : ℕ) (hbm : b*m=3*c+1) (hf : d*m=f) :
    (tau^b*phi^d)^m=tau*phi^f := by
  rw [(hcomm.pow_pow b d).mul_pow,←pow_mul,hbm,pow_add,pow_mul,hcube,
    one_pow,pow_one,one_mul,←pow_mul,hf]

/-- The same finite root has exact order m, including m=1. The group
parameter phi is the original finite field automorphism of order 3*f. -/
theorem finite_root_order {G : Type*} [Group G]
    (phi tau : G) (b c d m f : ℕ) (hd : 0<d)
    (hbm : b*m=3*c+1) (hf : d*m=f)
    (hphi : orderOf phi=3*f) (htau : tau=(phi^f)⁻¹) :
    orderOf (tau^b*phi^d)=m := by
  have he : f*b=d+3*d*c := by
    calc
      f*b=(d*m)*b := by rw [hf]
      _=d*(b*m) := by ring
      _=d*(3*c+1) := by rw [hbm]
      _=d+3*d*c := by ring
  have hword : tau^b*phi^d=((phi^(3*d))^c)⁻¹ := by
    rw [htau,inv_pow,←pow_mul,he,pow_add,mul_inv_rev,mul_assoc,
      inv_mul_cancel,mul_one,pow_mul]
  have hd0 : 3*d≠0 := by omega
  have hdiv : 3*d∣orderOf phi := by
    rw [hphi,←hf]
    exact ⟨m,by ring⟩
  have hbase : orderOf (phi^(3*d))=m := by
    rw [orderOf_pow_of_dvd hd0 hdiv,hphi,←hf,←Nat.mul_assoc]
    simp [hd.ne']
  rw [hword,orderOf_inv]
  have hc : (orderOf (phi^(3*d))).Coprime c := by
    rw [hbase]
    exact (correction_coprime b c m hbm).symm
  rw [hc.orderOf_pow,hbase]

end Feit.TrialityCoprimeOriginalBareRootR45

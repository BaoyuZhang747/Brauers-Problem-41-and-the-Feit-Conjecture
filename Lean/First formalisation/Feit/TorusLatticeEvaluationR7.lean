import Feit.SourceRankOneLatticePairingR5
import Mathlib.Tactic.Ring

/-! Literal lattice-monomial calculations for the SAME-psi toral evaluation.
Simultaneous coordinate changes retain the actual permutation. Determinant
one removes a common exponent, and fixed diagonal coordinates annihilate
the actual Frobenius coboundary. No published toral-character equality is
assumed or asserted by these group calculations. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.TorusLatticeEvaluationR7

variable (I T : Type*) [Fintype I] [CommGroup T]

def monomial (a : I → ℤ) (t : I → T) : T := ∏ i,t i ^ a i

theorem monomial_add (a b : I → ℤ) (t : I → T) :
    monomial I T (fun i => a i+b i) t=monomial I T a t*monomial I T b t := by
  simp only [monomial,zpow_add,Finset.prod_mul_distrib]

theorem monomial_constant (c : ℤ) (t : I → T) :
    monomial I T (fun _ => c) t=(∏ i,t i)^c := by
  simp only [monomial,Finset.prod_zpow]

theorem monomial_add_constant (a : I → ℤ) (c : ℤ) (t : I → T)
    (ht : ∏ i,t i=1) :
    monomial I T (fun i => a i+c) t=monomial I T a t := by
  rw [monomial_add,monomial_constant,ht,one_zpow,mul_one]

theorem monomial_coboundary (v : Equiv.Perm I) (Q : ℤ) (z : I → ℤ)
    (t : I → T) (ht : ∀ i,t (v i)=t i^Q) :
    monomial I T (fun i => Q*z (v i)-z i) t=1 := by
  have he : (∏ i,t i^(Q*z (v i)))=∏ i,t i^z i := by
    calc
      (∏ i,t i^(Q*z (v i)))=∏ i,(t i^Q)^z (v i) := by simp only [zpow_mul]
      _ = ∏ i,t (v i)^z (v i) := by simp only [←ht]
      _ = ∏ i,t i^z i := Equiv.prod_comp v (fun i => t i^z i)
  simp only [monomial,zpow_sub,←div_eq_mul_inv,Finset.prod_div_distrib,he,div_self']

theorem monomial_add_coboundary (v : Equiv.Perm I) (Q : ℤ) (a z : I → ℤ)
    (t : I → T) (ht : ∀ i,t (v i)=t i^Q) :
    monomial I T (fun i => a i+(Q*z (v i)-z i)) t=monomial I T a t := by
  rw [monomial_add,monomial_coboundary I T v Q z t ht,mul_one]

variable (J : Type*) [Fintype J] (e : I ≃ J)

theorem monomial_reindex (a : I → ℤ) (t : I → T) :
    monomial J T (a ∘ e.symm) (t ∘ e.symm)=monomial I T a t :=
  Equiv.prod_comp e.symm (fun i => t i^a i)

theorem monomial_reindex_left (a : I → ℤ) (t : J → T) :
    monomial J T (a ∘ e.symm) t=monomial I T a (t ∘ e) := by
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using
    monomial_reindex I T J e a (t ∘ e)

theorem fixed_reindex (v : Equiv.Perm I) (Q : ℤ) (t : I → T)
    (ht : ∀ i,t (v i)=t i^Q) (j : J) :
    (t ∘ e.symm) ((e.symm.trans (v.trans e)) j)=(t ∘ e.symm) j^Q := by
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply] using ht (e.symm j)

theorem relation_reindex (v : Equiv.Perm I) (Q h c : ℤ) (a b : I → ℤ)
    (hr : ∀ i,Q*a (v i)-a i=h*b i+c) (j : J) :
    Q*(a ∘ e.symm) ((e.symm.trans (v.trans e)) j)-(a ∘ e.symm) j=
      h*(b ∘ e.symm) j+c := by
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply] using hr (e.symm j)

theorem relation_constant_shift (v : Equiv.Perm I) (Q h c A : ℤ) (a b : I → ℤ)
    (hr : ∀ i,Q*a (v i)-a i=h*b i+c) (i : I) :
    Q*(a (v i)+A)-(a i+A)=h*b i+(c+(Q-1)*A) := by
  calc
    _ = (Q*a (v i)-a i)+(Q-1)*A := by ring
    _ = _ := by rw [hr]; ring

theorem relation_lift_shift (v : Equiv.Perm I) (Q h c : ℤ) (a b z : I → ℤ)
    (hr : ∀ i,Q*a (v i)-a i=h*b i+c) (i : I) :
    Q*(a (v i)+h*z (v i))-(a i+h*z i)=h*(b i+(Q*z (v i)-z i))+c := by
  calc
    _ = (Q*a (v i)-a i)+h*(Q*z (v i)-z i) := by ring
    _ = _ := by rw [hr]; ring

end Feit.TorusLatticeEvaluationR7

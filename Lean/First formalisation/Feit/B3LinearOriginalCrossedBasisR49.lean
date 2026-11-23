import Feit.B3LinearOriginalBlockSelectionR49

/-! The literal twelve-word basis gives whole H+HJ spanning and directness.
The six-dimensional A2 matrix-product basis is established background; its
images are exactly the first six HL words, and the other six use the SAME J.
No crossed decomposition or selected commutant statement is an input. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalCrossedBasisR49

variable {K H A I : Type*} [Field K] [Semiring H] [Algebra K H]
  [Semiring A] [Algebra K A] [Fintype I] [DecidableEq I]
  (eta : H →ₐ[K] A) (J : A)
  (bH : Module.Basis I K H) (bA : Module.Basis (I × Bool) K A)
  (hwords : ∀ l, bA l=eta (bH l.1)*(if l.2 then J else 1))

include hwords in
theorem whole_expansion (X Y : H) :
    eta X+eta Y*J = ∑ l : I × Bool,
      (if l.2 then bH.repr Y l.1 else bH.repr X l.1) • bA l := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,hwords]
  simp only [Bool.false_eq_true,↓reduceIte,mul_one,Finset.sum_add_distrib,
    ← smul_mul_assoc,← Finset.sum_mul]
  simp_rw [← map_smul]
  rw [← map_sum,← map_sum,bH.sum_repr,bH.sum_repr]
  exact add_comm _ _

include hwords in
theorem whole_span (T : A) : ∃ X Y : H, T=eta X+eta Y*J := by
  let X : H := ∑ k, bA.repr T (k,false) • bH k
  let Y : H := ∑ k, bA.repr T (k,true) • bH k
  refine ⟨X,Y,?_⟩
  rw [whole_expansion eta J bH bA hwords]
  have hX : ∀ k, bH.repr X k=bA.repr T (k,false) := by
    intro k
    exact congrFun (bH.repr_sum_self (fun i => bA.repr T (i,false))) k
  have hY : ∀ k, bH.repr Y k=bA.repr T (k,true) := by
    intro k
    exact congrFun (bH.repr_sum_self (fun i => bA.repr T (i,true))) k
  calc
    T = ∑ l, bA.repr T l • bA l := (bA.sum_repr T).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨k,b⟩ _
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte,hX,hY]

include hwords in
theorem whole_independent (X Y : H) (h : eta X+eta Y*J=0) : X=0 ∧ Y=0 := by
  rw [whole_expansion eta J bH bA hwords] at h
  have hc := congrArg (fun z : A => (bA.repr z : I × Bool → K)) h
  rw [bA.repr_sum_self] at hc
  have hX : bH.repr X=0 := by
    ext k
    have hk := congrFun hc (k,false)
    simpa only [Bool.false_eq_true,↓reduceIte,map_zero,Finsupp.zero_apply] using hk
  have hY : bH.repr Y=0 := by
    ext k
    have hk := congrFun hc (k,true)
    simpa only [↓reduceIte,map_zero,Finsupp.zero_apply] using hk
  exact ⟨bH.repr.injective (hX.trans (map_zero bH.repr).symm),
    bH.repr.injective (hY.trans (map_zero bH.repr).symm)⟩

set_option pp.maxSteps 20000 in
#check whole_expansion
set_option pp.maxSteps 20000 in
#check whole_span
set_option pp.maxSteps 20000 in
#check whole_independent
end Feit.B3LinearOriginalCrossedBasisR49

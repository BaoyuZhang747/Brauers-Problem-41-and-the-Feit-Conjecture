import Feit.TypeAVaryingTorusTupleR10

/-! Exact product evaluation after varying permutation transport. Integer
powers retain signs, and the same exponent array is reindexed by the
literal permutation prefixes. The local coordinate recurrence is explicit. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeATorusEvaluationProductR10
open TypeAVaryingTorusReturnR10 TypeAVaryingTorusTupleR10
variable {I T : Type} [Fintype I] [DecidableEq I] [CommGroup T]
  (r : ℕ) (e : Fin (r+1)→Equiv.Perm I) (q : ℤ)
  (u : Fin (r+1)→I→T)
  (hstep : ∀(j : Fin r) i,u j.succ (e j.castSucc i)=u j.castSucc i^q)

include hstep in
theorem coordinates_prefix (j : Fin (r+1)) (i : I) :
    u j (permutationPrefix (extend r e) j.val i)=u 0 i^(q^j.val) := by
  induction j using Fin.induction with
  | zero => simp [permutationPrefix,Equiv.Perm.one_def]
  | succ j ih =>
    change u j.castSucc (permutationPrefix (extend r e) j.val i)=u 0 i^(q^j.val) at ih
    simp only [Fin.val_succ,permutationPrefix,Equiv.Perm.mul_apply]
    rw [show extend r e j.val=e j.castSucc from extend_val r e j.castSucc,hstep,ih]
    rw [←zpow_mul,pow_succ]

private theorem product_zpow_sum (a : T) {J : Type} (s : Finset J) (z : J→ℤ) :
    (∏j∈s,a^z j)=a^(∑j∈s,z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add]

include hstep in
theorem evaluation_product (b : Fin (r+1)→I→ℤ) :
    (∏j,∏i,u j i^b j i)=
      ∏i,u 0 i^(∑j : Fin (r+1),q^j.val*b j (permutationPrefix (extend r e) j.val i)) := by
  calc
    _ = ∏j : Fin (r+1),∏i,u j (permutationPrefix (extend r e) j.val i)^
        b j (permutationPrefix (extend r e) j.val i) := by
      apply Finset.prod_congr rfl
      intro j _
      exact (Equiv.prod_comp (permutationPrefix (extend r e) j.val) (fun i=>u j i^b j i)).symm
    _ = ∏j : Fin (r+1),∏i,u 0 i^(q^j.val*b j (permutationPrefix (extend r e) j.val i)) := by
      simp only [coordinates_prefix r e q u hstep,←zpow_mul]
    _ = _ := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      exact product_zpow_sum (u 0 i) Finset.univ _

end Feit.TypeATorusEvaluationProductR10

import Feit.TypeAOrderedExponentTelescopeR10
import Feit.TypeAVaryingTorusTupleR10

/-! The integer telescope evaluated along the literal varying permutation
prefixes. The closing scale is separate; constants combine into one scalar.
No commutation of local permutations is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeATorusExponentReturnR10
open TypeAVaryingTorusReturnR10 TypeAVaryingTorusTupleR10
variable {I : Type} (r : ℕ) (e : Fin (r+1)→Equiv.Perm I)

theorem return_relation (q t h : ℤ) (a b : Fin (r+1)→I→ℤ) (c : Fin (r+1)→ℤ)
    (hs : ∀(j : Fin r) i,q*a j.succ (e j.castSucc i)-a j.castSucc i=
      h*b j.castSucc i+c j.castSucc)
    (ht : ∀i,t*a 0 (e (Fin.last r) i)-a (Fin.last r) i=
      h*b (Fin.last r) i+c (Fin.last r)) (i : I) :
    (q^r*t)*a 0 (permutationPrefix (extend r e) (r+1) i)-a 0 i =
      h*(∑j : Fin (r+1),q^j.val*b j (permutationPrefix (extend r e) j.val i))+
        ∑j : Fin (r+1),q^j.val*c j := by
  let idx : ℕ→Fin (r+1) := fun j=>if hj : j<r+1 then ⟨j,hj⟩ else 0
  have hidx (j : Fin (r+1)) : idx j.val=j := by
    simp only [idx,dif_pos j.isLt]
  have hend : idx (r+1)=0 := by simp [idx]
  have hp (j : Fin (r+1)) :
      permutationPrefix (extend r e) (j.val+1)=e j*permutationPrefix (extend r e) j.val := by
    rw [permutationPrefix,extend_val]
  let aa : ℕ→ℤ := fun j=>a (idx j) (permutationPrefix (extend r e) j i)
  let bb : ℕ→ℤ := fun j=>b (idx j) (permutationPrefix (extend r e) j i)
  let cc : ℕ→ℤ := fun j=>c (idx j)
  have hs' (j : ℕ) (hj : j<r) : q*aa (j+1)-aa j=h*bb j+cc j := by
    let z : Fin r := ⟨j,hj⟩
    have hi0 : idx j=z.castSucc := hidx z.castSucc
    have hi1 : idx (j+1)=z.succ := hidx z.succ
    have hv : permutationPrefix (extend r e) (j+1)=
        e z.castSucc*permutationPrefix (extend r e) j := hp z.castSucc
    simpa only [aa,bb,cc,hi0,hi1,hv,Equiv.Perm.mul_apply] using
      hs z (permutationPrefix (extend r e) j i)
  have ht' : t*aa (r+1)-aa r=h*bb r+cc r := by
    have hi : idx r=Fin.last r := hidx (Fin.last r)
    have hv : permutationPrefix (extend r e) (r+1)=
        e (Fin.last r)*permutationPrefix (extend r e) r := hp (Fin.last r)
    simpa only [aa,bb,cc,hend,hi,hv,Equiv.Perm.mul_apply] using
      ht (permutationPrefix (extend r e) r i)
  have he := TypeAOrderedExponentTelescopeR10.terminal q t h aa bb cc r hs' ht'
  rw [Finset.sum_range,Finset.sum_range] at he
  have hzero : idx 0=0 := hidx 0
  have hpzero : permutationPrefix (extend r e) 0=1 := rfl
  simpa only [aa,bb,cc,hend,hzero,hidx,hpzero,Equiv.Perm.one_apply] using he

end Feit.TypeATorusExponentReturnR10

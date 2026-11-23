import Feit.EvenUnitaryBlockCoordinatesR8
import Feit.OddUnitaryOddIndexR8

/-! Literal even/odd coordinate interleaving for the actual paired block.
The block rotation becomes the standard length-2s cycle, including its
last-to-first wrap. -/

noncomputable section
namespace Feit.EvenUnitaryInterleavingR8
open MarkedLinearParabolicGeometryR6

def pairEquiv (s : ℕ) : Index s 0 ≃ Fin s × Fin 2 where
  toFun
    | .inl i => (i, 0)
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr i) => (i, 1)
  invFun z := if z.2 = 0 then .inl z.1 else .inr (.inr z.1)
  left_inv i := by
    rcases i with i | (i | i)
    · simp
    · exact Fin.elim0 i
    · simp
  right_inv z := by
    rcases z with ⟨i,j⟩
    fin_cases j <;> simp

def indexEquiv (s : ℕ) : Index s 0 ≃ Fin (2*s) :=
  (pairEquiv s).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2)))

theorem index_first (s : ℕ) (i : Fin s) : (indexEquiv s (.inl i)).val = 2*i.val := by
  simp [indexEquiv, pairEquiv, finProdFinEquiv]

theorem index_last (s : ℕ) (i : Fin s) : (indexEquiv s (.inr (.inr i))).val = 2*i.val+1 := by
  simp [indexEquiv, pairEquiv, finProdFinEquiv, Nat.add_comm]

theorem rotation_index (s : ℕ) (hs : 0 < s) (i : Index s 0) :
    indexEquiv s (EvenUnitaryBlockCoordinatesR8.rotation s i) =
      finRotate (2*s) (indexEquiv s i) := by
  apply Fin.ext
  rw [OddUnitaryOddIndexR8.rotate_mod (2*s) (by omega)]
  rcases i with i | (i | i)
  · change (indexEquiv s (.inr (.inr i))).val = ((indexEquiv s (.inl i)).val+1)%(2*s)
    rw [index_first, index_last, Nat.mod_eq_of_lt (by omega)]
  · exact Fin.elim0 i
  · change (indexEquiv s (.inl (finRotate s i))).val =
      ((indexEquiv s (.inr (.inr i))).val+1)%(2*s)
    rw [index_first, index_last, OddUnitaryOddIndexR8.rotate_mod s hs]
    by_cases hi : i.val+1=s
    · rw [hi, Nat.mod_self]
      have hh : 2*i.val+1+1=2*s := by omega
      rw [hh, Nat.mod_self, Nat.mul_zero]
    · have hil : i.val+1<s := by omega
      rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt (by omega)]
      omega

end Feit.EvenUnitaryInterleavingR8

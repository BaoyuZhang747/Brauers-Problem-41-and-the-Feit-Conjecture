import Feit.TypeAProjectiveOppositeCycleR8
import Feit.TypeAProductTorusR8

/-! The generic product-torus point map has a literal matrix-PGL word.
The local lattice permutation is inverse to matrix reindex. Signed prime
powers come from actual field Frobenius. The predecessor specialization
is a generic right-shift carrier; manuscript dual identification requires
successor specialization and the explicit factor/arrow reversal. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveTorusWordR9
open Matrix TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8
open TypeADiagonalTorusRepresentationR8
variable (L : Type*) [Field L] [IsAlgClosed L]
variable (p : ℕ) [Fact p.Prime] [CharP L p]

def signedPower (b : Bool) (k : ℕ) : ℤ := if b then -((p^k : ℕ):ℤ) else ((p^k : ℕ):ℤ)

theorem unitAction_power (b : Bool) (k : ℕ) (x : Lˣ) :
    ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x=
      x^(signedPower p b k) := by
  have hx : Units.mapEquiv (iterateFrobeniusEquiv L p k).toMulEquiv x=x^(p^k) := by
    apply Units.ext
    rfl
  cases b
  · change Units.mapEquiv (iterateFrobeniusEquiv L p k).toMulEquiv x=x^((p^k:ℕ):ℤ)
    rw [hx,zpow_natCast]
  · change (Units.mapEquiv (iterateFrobeniusEquiv L p k).toMulEquiv x)⁻¹=x^(-((p^k:ℕ):ℤ))
    rw [hx,zpow_neg,zpow_natCast]

variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- This actual point word receives factor v(j), with the stated local matrix action. -/
def matrixWord (v : Equiv.Perm J) (e : J→Equiv.Perm I) (b : J→Bool) (k : J→ℕ)
    (x : J→ProjGenLinGroup I L) : J→ProjGenLinGroup I L :=
  fun j=>ProjectiveMatrixFrobeniusR7.action I L (e j) (b j)
    (iterateFrobeniusEquiv L p (k j)) (x (v j))

theorem product_torus_square (v : Equiv.Perm J) (e : J→Equiv.Perm I)
    (b : J→Bool) (k : J→ℕ) (i₀ : I) (t : J→ProjectiveDiagonal I Lˣ) :
    productEmbedding I L J (TypeAProductTorusR8.projectivePointMap J I Lˣ v
      (fun j=>(e j).symm) (fun j=>signedPower p (b j) (k j)) i₀ t)=
      matrixWord L p J I v e b k (productEmbedding I L J t) := by
  have ht (j : J) := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range (t j)
  choose u hu using ht
  have heq : t=(fun j=>QuotientGroup.mk' (commonScalar I Lˣ).range (u j)) := (funext hu).symm
  rw [heq,TypeAProductTorusR8.projectivePointMap_representative]
  funext j
  change embedding I L (QuotientGroup.mk' (commonScalar I Lˣ).range
    (fun i=>u (v j) ((e j).symm i)^signedPower p (b j) (k j)))=
      ProjectiveMatrixFrobeniusR7.action I L (e j) (b j) (iterateFrobeniusEquiv L p (k j))
        (embedding I L (QuotientGroup.mk' (commonScalar I Lˣ).range (u (v j))))
  rw [embedding_mk,embedding_mk,ProjectiveMatrixFrobeniusR7.action_mk,ambient_diagonal]
  apply congrArg ProjGenLinGroup.mk
  apply congrArg (ProjectiveDiagonalCentralizerR6.diagonalUnit L I)
  funext i
  exact (unitAction_power L p (b j) (k j) (u (v j) ((e j).symm i))).symm

/-- The right-shift factor permutation, including length one. -/
def previous (r : ℕ) : Equiv.Perm (Fin (r+1)) where
  toFun := Fin.cases (Fin.last r) (fun i=>i.castSucc)
  invFun := Fin.lastCases 0 (fun i=>i.succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

/-- Target-coordinate data put the wrap at zero, and A_i at i+1. -/
def targets {T : Type*} (r : ℕ) (a : ℕ→T) (wrap : T) : Fin (r+1)→T :=
  Fin.cases wrap (fun i=>a i.val)

theorem opposite_torus_square (r : ℕ) (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (k : ℕ→ℕ)
    (v : Equiv.Perm I) (c : Bool) (m : ℕ) (i₀ : I)
    (t : Fin (r+1)→ProjectiveDiagonal I Lˣ) :
    productEmbedding I L (Fin (r+1))
      (TypeAProductTorusR8.projectivePointMap (Fin (r+1)) I Lˣ (previous r)
        (fun j=>(targets r e v j).symm)
        (fun j=>signedPower p (targets r b c j) (targets r k m j)) i₀ t)=
      opposite I L (matrixSteps I L e b (fun j=>iterateFrobeniusEquiv L p (k j)))
        (ProjectiveMatrixFrobeniusR7.action I L v c (iterateFrobeniusEquiv L p m)) r
        (productEmbedding I L (Fin (r+1)) t) := by
  rw [product_torus_square L p (Fin (r+1)) I (previous r) (targets r e v)
    (targets r b c) (targets r k m) i₀ t]
  funext j
  cases j using Fin.cases <;> rfl

end Feit.TypeAProjectiveTorusWordR9

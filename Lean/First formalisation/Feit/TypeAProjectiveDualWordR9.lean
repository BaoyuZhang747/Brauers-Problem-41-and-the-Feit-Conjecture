import Feit.TypeAProjectiveTorusWordR9
import Feit.TypeAProjectiveFactorReversalR9

/-! Successor specialization of the actual projective product-torus word.
This is the left-shift dual POINT orientation for the manuscript primal
right-shift convention. Its reversal reuses the generic right carrier only
with reversed target arrows. Stable torus/series/return-word recognition
is not a consequence of this coordinate computation. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveDualWordR9
open Matrix CycleFactorReversalR9 TypeAProjectiveTorusWordR9
open TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8
open TypeADiagonalTorusRepresentationR8

variable (r : ℕ)
def successor : Equiv.Perm (Index r) where
  toFun := next r
  invFun := CycleFactorReversalR9.previous r
  left_inv j := by simp [next,CycleFactorReversalR9.previous]
  right_inv j := by simp [next,CycleFactorReversalR9.previous]

variable (L : Type*) [Field L] [IsAlgClosed L]
variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (I : Type*) [Fintype I] [DecidableEq I]

/-- The local lattice permutation is inverse to matrix reindex. -/
theorem left_torus_square (e : Index r→Equiv.Perm I) (b : Index r→Bool)
    (k : Index r→ℕ) (i₀ : I) (t : Index r→ProjectiveDiagonal I Lˣ) :
    productEmbedding I L (Index r)
      (TypeAProductTorusR8.projectivePointMap (Index r) I Lˣ (successor r)
        (fun j=>(e j).symm) (fun j=>signedPower p (b j) (k j)) i₀ t)=
      leftWord r (fun j=>ProjectiveMatrixFrobeniusR7.action I L (e j) (b j)
        (iterateFrobeniusEquiv L p (k j))) (productEmbedding I L (Index r) t) :=
  product_torus_square L p (Index r) I (successor r) e b k i₀ t

/-- This is the complete factor-and-arrow square on the genuine quotient
points. Coordinate zero, all local signs, powers and permutations remain. -/
theorem reversed_left_torus_square (e : Index r→Equiv.Perm I) (b : Index r→Bool)
    (k : Index r→ℕ) (i₀ : I) (t : Index r→ProjectiveDiagonal I Lˣ) :
    reverse r (productEmbedding I L (Index r)
      (TypeAProductTorusR8.projectivePointMap (Index r) I Lˣ (successor r)
        (fun j=>(e j).symm) (fun j=>signedPower p (b j) (k j)) i₀ t))=
      rightWord r (fun j=>ProjectiveMatrixFrobeniusR7.action I L
        (reverse r e j) (reverse r b j) (iterateFrobeniusEquiv L p (reverse r k j)))
        (productEmbedding I L (Index r) (reverse r t)) := by
  rw [left_torus_square]
  exact reversal_intertwines r (fun j=>ProjectiveMatrixFrobeniusR7.action I L
    (e j) (b j) (iterateFrobeniusEquiv L p (k j))) (productEmbedding I L (Index r) t)

/-- The reversal is an isomorphism of the actual quotient-point carriers,
and therefore it preserves fixedness of this precise dual point word. -/
theorem left_torus_fixed_iff (e : Index r→Equiv.Perm I) (b : Index r→Bool)
    (k : Index r→ℕ) (i₀ : I) (t : Index r→ProjectiveDiagonal I Lˣ) :
    TypeAProductTorusR8.projectivePointMap (Index r) I Lˣ (successor r)
      (fun j=>(e j).symm) (fun j=>signedPower p (b j) (k j)) i₀ t=t ↔
      rightWord r (fun j=>ProjectiveMatrixFrobeniusR7.action I L
        (reverse r e j) (reverse r b j) (iterateFrobeniusEquiv L p (reverse r k j)))
        (productEmbedding I L (Index r) (reverse r t))=
          productEmbedding I L (Index r) (reverse r t) := by
  rw [←reversed_left_torus_square]
  exact ((reverseMul r (ProjGenLinGroup I L)).injective.comp
    (productEmbedding_injective I L (Index r))).eq_iff.symm

end Feit.TypeAProjectiveDualWordR9

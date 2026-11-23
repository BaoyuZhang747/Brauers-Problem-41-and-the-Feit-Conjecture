import Feit.CentralQuotientFixedObstruction
import Feit.FiniteFieldScalarDescent

/-! Full special-linear matrix descent over a finite field. Each fixed
matrix entry descends by the proved scalar criterion; determinant one
descends by injectivity of algebraMap. No Lang theorem is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice
open Matrix
open CentralQuotientFixedObstruction

variable (k : Type*) [Field k] [Fintype k]
variable (n : Type*) [Fintype n] [DecidableEq n]

def specialLinearClosureFrobenius :
    SpecialLinearGroup n (AlgebraicClosure k) →* SpecialLinearGroup n (AlgebraicClosure k) :=
  SpecialLinearGroup.map (finiteFieldClosureFrobenius k)

@[simp] theorem specialLinearClosureFrobenius_entry
    (g : SpecialLinearGroup n (AlgebraicClosure k)) (i j : n) :
    specialLinearClosureFrobenius k n g i j = (g i j) ^ Fintype.card k := rfl

def finiteSpecialLinearMap : SpecialLinearGroup n k →*
    sourceFixed (specialLinearClosureFrobenius k n) where
  toFun g := ⟨SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) g, by
    apply SpecialLinearGroup.ext
    intro i j
    change (algebraMap k (AlgebraicClosure k) (g i j)) ^ Fintype.card k =
      algebraMap k (AlgebraicClosure k) (g i j)
    rw [← map_pow, FiniteField.pow_card]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' g h := by apply Subtype.ext; exact map_mul _ _ _

theorem finiteSpecialLinearMap_injective : Function.Injective (finiteSpecialLinearMap k n) := by
  intro g h he
  apply SpecialLinearGroup.ext
  intro i j
  apply (algebraMap k (AlgebraicClosure k)).injective
  exact congrArg (fun a : sourceFixed (specialLinearClosureFrobenius k n) => a.1 i j) he

theorem finiteSpecialLinearMap_surjective : Function.Surjective (finiteSpecialLinearMap k n) := by
  intro g
  have hentry (i j : n) : ∃ a : k, algebraMap k (AlgebraicClosure k) a = g.1 i j := by
    apply (finiteField_pow_fixed_iff k (g.1 i j)).mp
    exact congrArg (fun a : SpecialLinearGroup n (AlgebraicClosure k) => a i j) g.2
  let M : Matrix n n k := fun i j => (hentry i j).choose
  have hm : (algebraMap k (AlgebraicClosure k)).mapMatrix M =
      (g.1 : Matrix n n (AlgebraicClosure k)) := by
    ext i j
    exact (hentry i j).choose_spec
  have hdet : M.det = 1 := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [(algebraMap k (AlgebraicClosure k)).map_det, hm, g.1.2, map_one]
  refine ⟨⟨M, hdet⟩, ?_⟩
  apply Subtype.ext
  apply SpecialLinearGroup.ext
  intro i j
  exact (hentry i j).choose_spec

def finiteSpecialLinearEquiv : SpecialLinearGroup n k ≃*
    sourceFixed (specialLinearClosureFrobenius k n) :=
  MulEquiv.ofBijective (finiteSpecialLinearMap k n)
    ⟨finiteSpecialLinearMap_injective k n, finiteSpecialLinearMap_surjective k n⟩

@[simp] theorem finiteSpecialLinearEquiv_apply (g : SpecialLinearGroup n k) :
    (finiteSpecialLinearEquiv k n g).1 =
      SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) g := rfl

theorem finiteSpecialLinearEquiv_entry (g : SpecialLinearGroup n k) (i j : n) :
    (finiteSpecialLinearEquiv k n g).1 i j =
      algebraMap k (AlgebraicClosure k) (g i j) := rfl

end Feit.E7CoordinateLattice

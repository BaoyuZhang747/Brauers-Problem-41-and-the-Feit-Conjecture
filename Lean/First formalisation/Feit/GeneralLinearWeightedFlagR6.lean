import Feit.GeneralLinearTriangularSchemeR6

/-! The same weighted triangular scheme is the literal stabilizer of the
coordinate weight filtration over every commutative coefficient algebra.
The equivalence is proved using actual vectors and their original matrix action. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.GeneralLinearWeightedFlagR6
open Matrix GeneralLinearWeightedTriangularR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def flagSpace (t : ℤ) : Submodule A (I → A) where
  carrier := {x | ∀ i,w i<t → x i=0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

theorem single_mem (j : I) : Pi.single j (1:A)∈flagSpace I w A (w j) := by
  intro i hi
  have hij : i≠j := fun h => (ne_of_lt hi) (congrArg w h)
  simp [Pi.single_apply,hij]

theorem triangular_preserves (M : Matrix I I A) (hM : ∀ i j,w i<w j → M i j=0)
    (t : ℤ) (x : I → A) (hx : x∈flagSpace I w A t) : M*ᵥx∈flagSpace I w A t := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  change M i j*x j=0
  by_cases hjt:w j<t
  · rw [hx j hjt,mul_zero]
  · rw [hM i j (lt_of_lt_of_le hi (le_of_not_gt hjt)),zero_mul]

theorem mem_iff_preserves (g : GeneralLinearGroup I A) :
    g∈triangularGroup I w A ↔ ∀ t x,x∈flagSpace I w A t → g.val*ᵥx∈flagSpace I w A t := by
  rw [mem_triangularGroup]
  constructor
  · exact triangular_preserves I w A g.val
  · intro h i j hij
    have hx := h (w j) (Pi.single j 1) (single_mem I w A j)
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hx i hij

theorem flag_image_eq (g : GeneralLinearGroup I A) (hg:g∈triangularGroup I w A) (t : ℤ) :
    (fun x => g.val*ᵥx) '' (flagSpace I w A t:Set (I → A))=flagSpace I w A t := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_iff_preserves I w A g).mp hg t x hx
  · intro hy
    refine ⟨g⁻¹.val*ᵥy,(mem_iff_preserves I w A g⁻¹).mp
      ((triangularGroup I w A).inv_mem hg) t y hy,?_⟩
    change g.val*ᵥ(g⁻¹.val*ᵥy)=y
    rw [Matrix.mulVec_mulVec]
    change (g.val*g.inv)*ᵥy=y
    rw [g.val_inv,Matrix.one_mulVec]

theorem mem_iff_flag_stabilizer (g : GeneralLinearGroup I A) :
    g∈triangularGroup I w A ↔ ∀ t,
      (fun x => g.val*ᵥx) '' (flagSpace I w A t:Set (I → A))=flagSpace I w A t := by
  refine ⟨fun hg t => flag_image_eq I w A g hg t,?_⟩
  intro h
  apply (mem_iff_preserves I w A g).mpr
  intro t x hx
  change g.val*ᵥx∈(flagSpace I w A t:Set (I → A))
  rw [← h t]
  exact ⟨x,hx,rfl⟩

end Feit.GeneralLinearWeightedFlagR6

namespace Feit.GeneralLinearWeightedFlagSchemeR6
open Matrix
open GeneralLinearWeightedFlagR6 GeneralLinearTriangularSchemeR6
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

theorem factors_iff_flag_stabilizer (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔ ∀ t,
      (fun x => (GeneralLinearAffineGroupR6.pointEquiv K I A f).val*ᵥx) ''
        (flagSpace I w A t:Set (I → A))=flagSpace I w A t :=
  (factors_iff K I w A f).trans (mem_iff_flag_stabilizer I w A _)

end Feit.GeneralLinearWeightedFlagSchemeR6

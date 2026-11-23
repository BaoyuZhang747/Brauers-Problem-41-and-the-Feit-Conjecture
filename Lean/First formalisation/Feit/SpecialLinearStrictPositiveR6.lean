import Feit.SpecialLinearStrictEntriesR6
import Feit.WeightedUnipotentSubgroupsR2

/-! The actual strict kernel of the determinant-one triangular projection
has exactly the positive-weight matrix units as its literal GL image. The
inverse is constructed by the existing strict-entry assembly. This is an
identity of concrete subgroups, not a radical-maximality assertion. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictPositiveR6
open Matrix SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
open WeightedUnipotentSubgroupsR2

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (K : Type*) [Field K]

def inclusion : strictKernel I w K →* GeneralLinearGroup I K where
  toFun u := SpecialLinearGroup.toGL u.val.val
  map_one' := map_one SpecialLinearGroup.toGL
  map_mul' u v := map_mul SpecialLinearGroup.toGL u.val.val v.val.val

theorem inclusion_positive (u : strictKernel I w K) :
    inclusion I w K u∈unitSubgroup K w 1 (by decide) := by
  intro i j hij
  change (u.val.val.val-1) i j=0
  rw [Matrix.sub_apply,kernel_entry I w K u i j (by omega),sub_self]

theorem exists_preimage (g : GeneralLinearGroup I K)
    (hg : g∈unitSubgroup K w 1 (by decide)) :
    ∃u:strictKernel I w K,inclusion I w K u=g := by
  let x : PositiveEntry I w → K := fun ij => g.val ij.val.1 ij.val.2
  refine ⟨assemble I w K x,?_⟩
  apply Units.ext
  ext i j
  change (assemble I w K x).val.val.val i j=g.val i j
  rw [assemble_entry]
  by_cases hij:w j<w i
  · have hne : i≠j := fun he => (ne_of_lt hij) (congrArg w he.symm)
    simp only [dif_pos hij,Matrix.one_apply_ne hne,zero_add]
    rfl
  · have hz : (g.val-1) i j=0 := hg i j (by omega)
    rw [Matrix.sub_apply,sub_eq_zero] at hz
    simpa only [dif_neg hij,add_zero] using hz.symm

theorem range_eq : (inclusion I w K).range=unitSubgroup K w 1 (by decide) := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    exact inclusion_positive I w K u
  · exact exists_preimage I w K g

theorem exists_preimage_iff (g : GeneralLinearGroup I K) :
    (∃u:strictKernel I w K,inclusion I w K u=g) ↔
      g∈unitSubgroup K w 1 (by decide) := by
  change g∈(inclusion I w K).range ↔ _
  rw [range_eq]

end Feit.SpecialLinearStrictPositiveR6

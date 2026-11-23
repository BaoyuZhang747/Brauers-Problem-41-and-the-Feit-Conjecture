import Feit.LinearGraphFieldWordsR6

/-! The literal two-element cyclic subgroup acts by a chosen involution.
The definition retains its actual subgroup elements, including the identity. -/
noncomputable section
open scoped Classical
namespace Feit.BinaryInvolutionActionR8
variable {Q H : Type*} [Group Q] [Group H]
  (g : Q) (hg : g*g=1) (hgne : g≠1) (h : H) (hh : h*h=1)

include hg in
theorem cases_mem (q : Q) (hq : q∈Subgroup.zpowers g) : q=1 ∨ q=g := by
  rw [Subgroup.zpowers_eq_closure] at hq
  induction hq using Subgroup.closure_induction with
  | mem x hx => exact Or.inr (Set.mem_singleton_iff.mp hx)
  | one => exact Or.inl rfl
  | mul x y hx hy ihx ihy =>
      rcases ihx with rfl|rfl <;> rcases ihy with rfl|rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl hg
  | inv x hx ih =>
      rcases ih with rfl|rfl
      · exact Or.inl inv_one
      · exact Or.inr ((inv_eq_iff_mul_eq_one).mpr hg)

def action : Subgroup.zpowers g→*H where
  toFun x := if x.val=1 then 1 else h
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases cases_mem g hg x.val x.property with hx|hx <;>
      rcases cases_mem g hg y.val y.property with hy|hy <;>
      simp only [Subgroup.coe_mul,hx,hy,one_mul,mul_one,hg,hgne,if_pos,ite_false,hh]

theorem action_one : action g hg hgne h hh 1=1 := map_one _

theorem action_generator : action g hg hgne h hh ⟨g,Subgroup.mem_zpowers g⟩=h :=
  if_neg hgne

theorem action_apply (x : Subgroup.zpowers g) :
    action g hg hgne h hh x=if x.val=1 then 1 else h := rfl

end Feit.BinaryInvolutionActionR8

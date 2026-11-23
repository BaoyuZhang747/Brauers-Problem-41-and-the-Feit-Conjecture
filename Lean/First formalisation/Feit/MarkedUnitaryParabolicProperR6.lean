import Feit.MarkedUnitarySpecialProjectionR6

/-! The actual marked unitary parabolic is proper: the form matrix itself
is a unitary transformation swapping the two outside spaces. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryParabolicProperR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitarySpecialProjectionR6
open QuadraticFiniteFieldTraceOneR2 FiniteUnitaryFixedMatricesR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem formUnit_mem_unitary : formUnit K l v∈hyperbolicGU F K hquad l v := by
  rw [hyperbolicGU,mem_unitaryGroup]
  change ((formUnit K l v).val.map (sigma F K hquad)).transpose *
    (formUnit K l v).val*(formUnit K l v).val=(formUnit K l v).val
  rw [form_hermitian]
  have hm := (formUnit K l v).inv_val
  change ((formUnit K l v)⁻¹).val*(formUnit K l v).val=1 at hm
  rw [formUnit_inv] at hm
  rw [hm,one_mul]

theorem formUnit_not_mem_parabolic (hl : 0<l) :
    formUnit K l v∉MarkedUnitaryFlagR6.parabolic F K hquad l v := by
  intro hg
  have hz : (formUnit K l v).val (.inr (.inr ⟨0,hl⟩)) (.inl ⟨0,hl⟩)=0 :=
    hg.1 (by simp)
  rw [form_last_first,if_pos rfl] at hz
  exact one_ne_zero hz

theorem parabolic_lt_unitary (hl : 0<l) :
    MarkedUnitaryFlagR6.parabolic F K hquad l v<hyperbolicGU F K hquad l v := by
  refine lt_iff_le_and_ne.mpr ⟨inf_le_right,?_⟩
  intro he
  apply formUnit_not_mem_parabolic F K hquad l v hl
  rw [he]
  exact formUnit_mem_unitary F K hquad l v

theorem inclusion_not_surjective (hl : 0<l) :
    ¬Function.Surjective (parabolicInclusion F K hquad l v) := by
  intro hs
  obtain ⟨g,hg⟩ := hs ⟨formUnit K l v,formUnit_mem_unitary F K hquad l v⟩
  have hv : g.val=formUnit K l v := congrArg Subtype.val hg
  exact formUnit_not_mem_parabolic F K hquad l v hl (hv ▸ g.property)

theorem standard_image_ne_top (hl : 0<l) :
    ((standardEquiv F K hquad l v).toMonoidHom.comp
      (parabolicInclusion F K hquad l v)).range≠⊤ := by
  intro he
  apply inclusion_not_surjective F K hquad l v hl
  intro g
  have hm : standardEquiv F K hquad l v g∈
      ((standardEquiv F K hquad l v).toMonoidHom.comp
        (parabolicInclusion F K hquad l v)).range := by rw [he]; trivial
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,(standardEquiv F K hquad l v).injective ht⟩

end Feit.MarkedUnitaryParabolicProperR6

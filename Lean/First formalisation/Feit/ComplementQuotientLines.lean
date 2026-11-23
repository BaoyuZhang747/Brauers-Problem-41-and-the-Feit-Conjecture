import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.OrderOfElement

/-! Lines inflated from an actual quotient retain their exact order on
an actual complement. The core fact only requires surjectivity of the
actual map to the quotient; no assertion about Sylow groups in the larger
ambient group is used. -/

noncomputable section
namespace Feit.ComplementQuotientLines

variable {A E Q C : Type*} [Group A] [Group E] [Group Q] [CommGroup C]

theorem orderOf_comp_of_surjective (f : E →* Q) (hf : Function.Surjective f)
    (ν : Q →* C) : orderOf (ν.comp f) = orderOf ν := by
  apply orderOf_injective (MonoidHom.compHom' f)
  intro ν μ h
  apply MonoidHom.ext
  intro q
  obtain ⟨e, rfl⟩ := hf q
  exact DFunLike.congr_fun h e

variable (B H : Subgroup A) [B.Normal] (hcomp : B.IsComplement' H)

def quotientEquiv : H ≃* A ⧸ B := hcomp.symm.QuotientMulEquiv.symm

@[simp] theorem quotientEquiv_apply (h : H) :
    quotientEquiv B H hcomp h = QuotientGroup.mk' B (h : A) := rfl

include hcomp in
theorem quotient_on_complement_surjective :
    Function.Surjective ((QuotientGroup.mk' B).comp H.subtype) :=
  (quotientEquiv B H hcomp).surjective

include hcomp in
/-- Exact order of the actual inflated quotient line on the complement. -/
theorem quotient_line_restriction_order (ν : A ⧸ B →* C) :
    orderOf ((ν.comp (QuotientGroup.mk' B)).comp H.subtype) = orderOf ν :=
  orderOf_comp_of_surjective ((QuotientGroup.mk' B).comp H.subtype)
    (quotient_on_complement_surjective B H hcomp) ν

include hcomp in
/-- Equivalent form starting from a genuine ambient line trivial on B. -/
theorem line_restriction_order (ν : A →* C) (hB : B ≤ ν.ker) :
    orderOf (ν.comp H.subtype) = orderOf ν := by
  let νbar := QuotientGroup.lift B ν hB
  have he : νbar.comp (QuotientGroup.mk' B) = ν := by
    ext a
    rfl
  rw [← he]
  exact (quotient_line_restriction_order B H hcomp νbar).trans
    (orderOf_comp_of_surjective (QuotientGroup.mk' B)
      (QuotientGroup.mk'_surjective B) νbar).symm

variable {M : Type*} [Group M] (φ : E →* MulAut M)

theorem semidirect_line_restriction (ν : E →* C) :
    (ν.comp (SemidirectProduct.rightHom : M ⋊[φ] E →* E)).comp
      SemidirectProduct.inr = ν := by
  ext e
  simp

theorem semidirect_line_restriction_order (ν : E →* C) :
    orderOf ((ν.comp (SemidirectProduct.rightHom : M ⋊[φ] E →* E)).comp
      SemidirectProduct.inr) = orderOf ν := by
  rw [semidirect_line_restriction]

end Feit.ComplementQuotientLines

import Feit.LangFixedTransporterR3

/-! Fixed-group coordinates from an ACTUAL Lang solution, with exact
orientation. If h⁻¹ F₀(h)=P, conjugation by h intertwines Int(P)∘F₀ with
F₀. The original h is retained in both directions and in every value.
This proves group algebra from the explicit witness; it does not assert
Lang surjectivity or supply a published input or a source conjugator. -/

noncomputable section
namespace Feit.InnerTwistFixedCoordinatesR6
open LangFixedTransporterR3

variable {G : Type*} [Group G] (F0 : MulAut G) (P h : G)

def innerTwist : MulAut G := MulAut.conj P*F0

theorem innerTwist_apply (g : G) : innerTwist F0 P g = P*F0 g*P⁻¹ := rfl

variable (hLang : h⁻¹*F0 h=P)
include hLang

theorem solution_equation : F0 h=h*P := by
  rw [← hLang, mul_inv_cancel_left]

theorem conjugation_intertwines (g : G) :
    F0 (h*g*h⁻¹) = h*innerTwist F0 P g*h⁻¹ := by
  rw [map_mul, map_mul, map_inv, solution_equation F0 P h hLang,
    innerTwist_apply]
  simp only [mul_inv_rev, mul_assoc]

theorem conjugation_mem_fixed_iff (g : G) :
    MulAut.conj h g ∈ fixedSubgroup F0 ↔ g ∈ fixedSubgroup (innerTwist F0 P) := by
  change F0 (h*g*h⁻¹)=h*g*h⁻¹ ↔ innerTwist F0 P g=g
  rw [conjugation_intertwines F0 P h hLang]
  exact (MulAut.conj h).injective.eq_iff

def fixedConjugation : fixedSubgroup (innerTwist F0 P) ≃* fixedSubgroup F0 where
  toFun g := ⟨MulAut.conj h g.val, (conjugation_mem_fixed_iff F0 P h hLang g.val).mpr g.property⟩
  invFun g := ⟨(MulAut.conj h).symm g.val, by
    apply (conjugation_mem_fixed_iff F0 P h hLang _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((MulAut.conj h).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((MulAut.conj h).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((MulAut.conj h).map_mul g.val k.val)

theorem fixedConjugation_val (g : fixedSubgroup (innerTwist F0 P)) :
    (fixedConjugation F0 P h hLang g).val = h*g.val*h⁻¹ := rfl

theorem fixedConjugation_symm_val (g : fixedSubgroup F0) :
    ((fixedConjugation F0 P h hLang).symm g).val = h⁻¹*g.val*h := rfl

theorem fixedConjugation_determinant {A : Type*} [CommGroup A] (delta : G →* A)
    (g : fixedSubgroup (innerTwist F0 P)) :
    delta (fixedConjugation F0 P h hLang g).val = delta g.val := by
  rw [fixedConjugation_val, map_mul, map_mul, map_inv]
  simp [mul_comm, mul_left_comm, mul_assoc]

def fixedKernelConjugation {A : Type*} [CommGroup A] (delta : G →* A) :
    (delta.comp (fixedSubgroup (innerTwist F0 P)).subtype).ker ≃*
      (delta.comp (fixedSubgroup F0).subtype).ker where
  toFun g := ⟨fixedConjugation F0 P h hLang g.val, by
    change delta (fixedConjugation F0 P h hLang g.val).val=1
    rw [fixedConjugation_determinant]
    exact g.property⟩
  invFun g := ⟨(fixedConjugation F0 P h hLang).symm g.val, by
    change delta ((fixedConjugation F0 P h hLang).symm g.val).val=1
    have hd := fixedConjugation_determinant F0 P h hLang delta
      ((fixedConjugation F0 P h hLang).symm g.val)
    rw [MulEquiv.apply_symm_apply] at hd
    exact hd.symm.trans g.property⟩
  left_inv g := Subtype.ext ((fixedConjugation F0 P h hLang).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((fixedConjugation F0 P h hLang).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((fixedConjugation F0 P h hLang).map_mul g.val k.val)

theorem fixedKernelConjugation_val {A : Type*} [CommGroup A] (delta : G →* A)
    (g : (delta.comp (fixedSubgroup (innerTwist F0 P)).subtype).ker) :
    (fixedKernelConjugation F0 P h hLang delta g).val.val = h*g.val.val*h⁻¹ := rfl

end Feit.InnerTwistFixedCoordinatesR6

import Feit.InnerTwistFixedCoordinatesR6

/-! Lang surjectivity under actual equivariant group coordinates and inner
twists. The conjugating element is obtained from the given Lang surjectivity
at P; it is not an additional premise. The construction retains the full
ordered target and the exact h^-1*F(h) orientation. -/

noncomputable section
namespace Feit.LangInnerTwistSurjectivityR6
open LangFixedTransporterR3 InnerTwistFixedCoordinatesR6

variable {G H : Type*} [Group G] [Group H]

theorem equation_iff (F : MulAut G) (F' : MulAut H) (e : H ≃* G)
    (he : ∀ x, F (e x)=e (F' x)) (x a : H) :
    x⁻¹*F' x=a ↔ (e x)⁻¹*F (e x)=e a := by
  have ht : (e x)⁻¹*F (e x)=e (x⁻¹*F' x) := by
    rw [he, map_mul, map_inv]
  rw [ht]
  exact e.injective.eq_iff.symm

theorem surjective_iff (F : MulAut G) (F' : MulAut H) (e : H ≃* G)
    (he : ∀ x, F (e x)=e (F' x)) :
    Function.Surjective (fun x : G => x⁻¹*F x) ↔
      Function.Surjective (fun x : H => x⁻¹*F' x) := by
  constructor
  · intro hLang
    apply lang_surjective_of_equivariant_equiv F' F e.symm _ hLang
    intro g
    apply e.injective
    rw [MulEquiv.apply_symm_apply, ← he, MulEquiv.apply_symm_apply]
  · exact lang_surjective_of_equivariant_equiv F F' e he

theorem exists_innerTwist_solution (F : MulAut G) (P : G)
    (hLang : Function.Surjective (fun x : G => x⁻¹*F x)) (a : G) :
    ∃ h y : G, h⁻¹*F h=P ∧ y⁻¹*F y=h*a*h⁻¹ ∧
      (h⁻¹*y*h)⁻¹*innerTwist F P (h⁻¹*y*h)=a := by
  obtain ⟨h, hh⟩ := hLang P
  obtain ⟨y, hy⟩ := hLang (h*a*h⁻¹)
  refine ⟨h, y, hh, hy, ?_⟩
  have hx := (equation_iff F (innerTwist F P) (MulAut.conj h)
    (conjugation_intertwines F P h hh) ((MulAut.conj h).symm y) a).mpr
    (by simpa only [MulEquiv.apply_symm_apply, MulAut.conj_apply] using hy)
  simpa only [MulAut.conj_symm_apply] using hx

theorem innerTwist_surjective (F : MulAut G) (P : G)
    (hLang : Function.Surjective (fun x : G => x⁻¹*F x)) :
    Function.Surjective (fun x : G => x⁻¹*innerTwist F P x) := by
  intro a
  obtain ⟨h, y, _, _, hx⟩ := exists_innerTwist_solution F P hLang a
  exact ⟨h⁻¹*y*h, hx⟩

theorem innerTwist_surjective_iff (F : MulAut G) (P : G) :
    Function.Surjective (fun x : G => x⁻¹*innerTwist F P x) ↔
      Function.Surjective (fun x : G => x⁻¹*F x) := by
  constructor
  · intro hLang
    have ht : innerTwist (innerTwist F P) P⁻¹=F := by
      apply MulEquiv.ext
      intro x
      rw [innerTwist_apply, innerTwist_apply, inv_inv]
      simp [mul_assoc]
    simpa only [ht] using innerTwist_surjective (innerTwist F P) P⁻¹ hLang
  · exact innerTwist_surjective F P

end Feit.LangInnerTwistSurjectivityR6

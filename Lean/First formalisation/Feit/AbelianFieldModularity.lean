import Feit.CyclotomicGalois
import Mathlib.Algebra.Group.Subgroup.Order

/-! The actual modular law for finite abelian Galois fields, proved through
the Galois correspondence. This law allows relative primary intersections
to be written as the common base composited with pure primary intersections. -/

noncomputable section
namespace Feit.AbelianFieldModularity
open scoped IsMulCommutative

theorem sup_inf_eq (E : Type*) [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (K F A : IntermediateField ℚ E) (hKF : K ≤ F) :
    K ⊔ (F ⊓ A) = F ⊓ (K ⊔ A) := by
  let e := IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := E)
  apply e.injective
  simp only [map_sup, map_inf]
  simpa only [inf_comm] using
    (sup_inf_assoc_of_le (e A) (e.monotone hKF)).symm

theorem sup_inf_eq_in_complex {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (K F A : IntermediateField ℚ ℂ) (hKE : K ≤ E) (hFE : F ≤ E)
    (hAE : A ≤ E) (hKF : K ≤ F) :
    K ⊔ (F ⊓ A) = F ⊓ (K ⊔ A) := by
  have h : (IntermediateField.restrict hKE : IntermediateField ℚ E) ⊔
      (IntermediateField.restrict hFE ⊓ IntermediateField.restrict hAE) =
      IntermediateField.restrict hFE ⊓
        (IntermediateField.restrict hKE ⊔ IntermediateField.restrict hAE) :=
    @sup_inf_eq E _ (IntermediateField.algebra' E) _ ‹IsAbelianGalois ℚ E›
    (IntermediateField.restrict hKE) (IntermediateField.restrict hFE) (IntermediateField.restrict hAE)
    (fun x hx => (IntermediateField.mem_restrict hFE x).mpr
      (hKF ((IntermediateField.mem_restrict hKE x).mp hx)))
  have hl := congrArg (fun X : IntermediateField ℚ E => X.map E.val) h
  have hK : (IntermediateField.restrict hKE).map E.val = K :=
    IntermediateField.lift_restrict hKE
  have hF : (IntermediateField.restrict hFE).map E.val = F :=
    IntermediateField.lift_restrict hFE
  have hA : (IntermediateField.restrict hAE).map E.val = A :=
    IntermediateField.lift_restrict hAE
  rw [IntermediateField.map_sup, IntermediateField.map_inf,
    IntermediateField.map_inf, IntermediateField.map_sup, hK, hF, hA] at hl
  exact hl

theorem subfield_isAbelianGalois {n : ℕ} (hn : 0 < n)
    (F : IntermediateField ℚ ℂ) (hF : F ≤ cyclotomicField n) : IsAbelianGalois ℚ F := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hab : IsAbelianGalois ℚ (cyclotomicField n) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ (cyclotomicField n)
  exact @IsAbelianGalois.of_algHom ℚ F (cyclotomicField n) _ _ _ _ _
    (IntermediateField.inclusion hF) hab

end Feit.AbelianFieldModularity

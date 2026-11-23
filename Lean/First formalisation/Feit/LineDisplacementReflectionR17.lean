import Feit.CarterRelativeActionR14

/-! Recover the actual linear reflection functional from displacement on
one nonzero line. This uses its literal span coordinate, without a metric. -/
noncomputable section
namespace Feit.LineDisplacementReflectionR17

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (e : V ≃ₗ[K] V) (r : V) (hr : r ≠ 0)
  (hline : ∀ x, e x - x ∈ Submodule.span K {r})

def coroot : Module.Dual K V :=
  (LinearEquiv.coord K V r hr).toLinearMap.comp
    ((LinearMap.id - e.toLinearMap).codRestrict (Submodule.span K {r}) (by
      intro x
      change x - e x ∈ Submodule.span K {r}
      simpa only [neg_sub] using (Submodule.span K {r}).neg_mem (hline x)))

theorem coroot_smul (x : V) : coroot e r hr hline x • r = x - e x := by
  exact LinearEquiv.coord_apply_smul K V r hr
    ⟨x - e x, by simpa only [neg_sub] using
      (Submodule.span K {r}).neg_mem (hline x)⟩

theorem coroot_self (hneg : e r = -r) : coroot e r hr hline r = 2 := by
  apply smul_left_injective K hr
  change coroot e r hr hline r • r = (2 : K) • r
  rw [coroot_smul, hneg, two_smul]
  abel

theorem eq_reflection (hneg : e r = -r) :
    e = Module.reflection (coroot_self e r hr hline hneg) := by
  apply LinearEquiv.ext
  intro x
  rw [Module.reflection_apply, coroot_smul]
  abel

theorem coroot_unique (f : Module.Dual K V)
    (hf : ∀ x, e x = x - f x • r) : coroot e r hr hline = f := by
  apply LinearMap.ext
  intro x
  apply smul_left_injective K hr
  change coroot e r hr hline x • r = f x • r
  rw [coroot_smul, hf]
  abel

end Feit.LineDisplacementReflectionR17

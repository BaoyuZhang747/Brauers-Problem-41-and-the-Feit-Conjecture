import Feit.CarterOriginalPositiveConjugateR16

/-! Preserve the prescribed rational parameter when transporting a positive
normalization across a scalar conjugacy of the original coefficient operators.
The final comparison retains an already selected original normalization. -/
noncomputable section
namespace Feit.PositiveNormalizationPullbackR19
open CarterOriginalPositiveConjugateR16

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem exists_with_parameter
    (e : V ≃ₗ[ℂ] W) (E : Module.End ℂ V) (E' : Module.End ℂ W)
    (s c : ℂ) (hs : s ≠ 0) (hc : c ≠ 0)
    (hline : e.toLinearMap.comp ((s • E).comp e.symm.toLinearMap) = c • E')
    (t : ℂ × ℚ) (ht : PositiveNormalization E' t) :
    ∃ a : ℂ, PositiveNormalization E (a, t.2) := by
  let Phi := e.conjAlgEquiv ℂ
  have hline' : Phi (s • E) = c • E' := hline
  let a := (t.1 / c) * s
  have ha : a ≠ 0 := mul_ne_zero (div_ne_zero ht.1 hc) hs
  have hv : Phi (a • E) = t.1 • E' := by
    calc
      Phi (a • E) = Phi ((t.1 / c) • (s • E)) := by rw [smul_smul]
      _ = (t.1 / c) • Phi (s • E) := map_smul Phi _ _
      _ = t.1 • E' := by rw [hline', smul_smul, div_mul_cancel₀ _ hc]
  refine ⟨a, ha, ht.2.1, ?_⟩
  apply Phi.injective
  simpa only [map_mul, map_add, map_smul, map_one, hv] using ht.2.2

theorem selected_parameter_eq
    (e : V ≃ₗ[ℂ] W) (E : Module.End ℂ V) (E' : Module.End ℂ W)
    (s c : ℂ) (hs : s ≠ 0) (hc : c ≠ 0)
    (hline : e.toLinearMap.comp ((s • E).comp e.symm.toLinearMap) = c • E')
    (hind : ∀ a : ℂ, a ≠ 0 →
      LinearIndependent ℂ ![a • E, (1 : Module.End ℂ V)])
    (t : ℂ × ℚ) (ht : PositiveNormalization E' t)
    (r : ℂ × ℚ) (hr : PositiveNormalization E r) :
    r.2 = t.2 := by
  obtain ⟨a, ha, hq, hquad⟩ :=
    exists_with_parameter e E E' s c hs hc hline t ht
  have hscaled :
      ((r.1 / a) • (a • E)) * ((r.1 / a) • (a • E)) =
        ((r.2 : ℂ) - 1) • ((r.1 / a) • (a • E)) +
          (r.2 : ℂ) • (1 : Module.End ℂ V) := by
    simpa only [smul_smul, div_mul_cancel₀ _ ha] using hr.2.2
  exact (HeckePositiveParameterUniquenessR16.scalar_and_parameter
    (a • E) (hind a ha) r.2 t.2 hr.2.1 hq (r.1 / a) hquad hscaled).2

end Feit.PositiveNormalizationPullbackR19

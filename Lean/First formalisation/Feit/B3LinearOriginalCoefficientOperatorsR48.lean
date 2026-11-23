import Feit.B3LinearOriginalProjectorR46

/-! Coefficient fixation of the original linear B3 operators. The same raw
T1,T2,J response fixes the corrected operator C=(T1*T2*T1)^-1*J.
A rational six-word expansion of the particular matrix unit gives its
fixation. Arbitrary complex six-word coefficients would not suffice.
No corrected-operator or matrix-unit fixation is a source premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalCoefficientOperatorsR48
open Representation HeckeBlockCorrectionR14 B3LinearOriginalProjectorR46
open B3LinearCrossedOperatorsR46

variable {G V A : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [Ring A] [Algebra ℂ A]
  (rho : Representation ℂ G V) (alpha : A →ₐ[ℂ] IntertwiningMap rho rho)
  (sigma : ℂ ≃ₐ[ℚ] ℂ) (S : V →ₛₗ[sigma.toRingEquiv.toRingHom] V)
  (a b j : Aˣ)
  (ha : ∀ x, S (actionMap rho alpha (a : A) x) = actionMap rho alpha (a : A) (S x))
  (hb : ∀ x, S (actionMap rho alpha (b : A) x) = actionMap rho alpha (b : A) (S x))
  (hj : ∀ x, S (actionMap rho alpha (j : A) x) = actionMap rho alpha (j : A) (S x))

include ha hb in
theorem original_word_fixed (k : Fin 6) (x : V) :
    S (actionMap rho alpha (word (a : A) (b : A) k) x) =
      actionMap rho alpha (word (a : A) (b : A) k) (S x) := by
  fin_cases k <;>
    simp [word, map_mul, Module.End.mul_apply]
  · exact ha x
  · exact hb x
  · exact (ha _).trans (congrArg (actionMap rho alpha (a : A)) (hb x))
  · exact (hb _).trans (congrArg (actionMap rho alpha (b : A)) (ha x))
  · exact (ha _).trans (congrArg (actionMap rho alpha (a : A))
      ((hb _).trans (congrArg (actionMap rho alpha (b : A)) (ha x))))

include ha hb in
/-- Apply to the particular rational matrix unit e=eta(Eii). -/
theorem original_rational_matrix_unit_fixed (e : A)
    (he : ∃ coeff : Fin 6 → ℚ,
      e = ∑ k, (coeff k : ℂ) • word (a : A) (b : A) k) (x : V) :
    S (actionMap rho alpha e x) = actionMap rho alpha e (S x) := by
  obtain ⟨coeff,rfl⟩ := he
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smulₛₗ]
  change sigma (coeff k : ℂ) • S (actionMap rho alpha (word (a : A) (b : A) k) x) =
    (coeff k : ℂ) • actionMap rho alpha (word (a : A) (b : A) k) (S x)
  have hc : sigma (coeff k : ℂ) = (coeff k : ℂ) := sigma.commutes (coeff k)
  rw [hc]
  exact congrArg (fun v : V => (coeff k : ℂ) • v)
    (original_word_fixed rho alpha sigma S a b ha hb k x)

include ha hb hj in
theorem original_corrected_fixed (x : V) :
    S (actionMap rho alpha ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A) x) =
      actionMap rho alpha ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A) (S x) := by
  have hlong : ∀ y, S ((actingUnit rho alpha (longest a b) : Module.End ℂ V) y) =
      (actingUnit rho alpha (longest a b) : Module.End ℂ V) (S y) := by
    intro y
    change S (actionMap rho alpha ((longest a b : Aˣ) : A) y) =
      actionMap rho alpha ((longest a b : Aˣ) : A) (S y)
    simp only [longest, Units.val_mul, map_mul, Module.End.mul_apply, ha, hb]
  have hinv := semilinear_inv_commutes rho alpha sigma.toRingEquiv.toRingHom S
    (longest a b) hlong
  simp only [B3LinearCrossedOperatorsR46.corrected, Units.val_mul, map_mul,
    Module.End.mul_apply]
  change S ((↑(actingUnit rho alpha (longest a b))⁻¹ : Module.End ℂ V)
      (actionMap rho alpha (j : A) x)) =
    (↑(actingUnit rho alpha (longest a b))⁻¹ : Module.End ℂ V)
      (actionMap rho alpha (j : A) (S x))
  rw [hinv, hj]

end Feit.B3LinearOriginalCoefficientOperatorsR48

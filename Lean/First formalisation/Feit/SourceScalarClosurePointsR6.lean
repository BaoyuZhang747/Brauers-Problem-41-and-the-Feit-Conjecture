import Feit.SourceScalarClosureActionR6
import Feit.MarkedScalarLabelActionsR6

/-! Whole-unit point functions for the actual coefficient and scalar actions.
The zero extension is included. Hence two original labels with the same full
point function remain equal after either actual action, even when their
Frobenius groups and positive period levels differ. -/

noncomputable section
namespace Feit.SourceScalarClosurePointsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceScalarCyclotomicLabelsR6 SourceScalarLabelActionR5
open ScalarLabelPointExtensionR6 SourceScalarClosureActionR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀x,phi x=x^Q) (hQ : (Q:L)=0)
  (d : ℕ) (hd : 0<d) (n : ℕ) [Finite (fixedTorus phi d)]

theorem pointLabel_power (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : ScalarLabels L phi d n) (x : Lˣ) :
    pointLabel L phi d n (scalarLabelPower F L p psi phi Q hphi hQ d hd n sigma lam)
      (scalarAut L p psi sigma x) = pointLabel L phi d n lam x := by
  by_cases hx : x ∈ fixedTorus phi d
  · rw [scalarAut_eq_power F L p psi phi Q hphi hQ d hd sigma ⟨x,hx⟩]
    change pointLabel L phi d n _ (scalarPower F L p psi phi Q hphi hQ d hd sigma ⟨x,hx⟩).val =
      pointLabel L phi d n lam (⟨x,hx⟩ : fixedTorus phi d).val
    rw [pointLabel_apply,pointLabel_apply]
    exact MarkedScalarLabelActionsR6.point_power F L p psi phi Q hphi hQ d hd n sigma lam ⟨x,hx⟩
  · have hy := (scalarAut_mem_iff F L p psi phi Q hphi hQ d hd sigma x).not.mpr hx
    rw [pointLabel_outside _ _ _ _ _ _ hy,pointLabel_outside _ _ _ _ _ _ hx]

theorem pointLabel_scalar (c : fixedTorus phi 1) (lam : ScalarLabels L phi d n) (x : Lˣ) :
    pointLabel L phi d n (scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam)
      (c.val*x) = pointLabel L phi d n lam x := by
  let a := DivisorTorusPairingR4.inclusion phi 1 d (one_dvd d) c
  by_cases hx : x ∈ fixedTorus phi d
  · change pointLabel L phi d n _ (a*⟨x,hx⟩).val =
      pointLabel L phi d n lam (⟨x,hx⟩ : fixedTorus phi d).val
    rw [pointLabel_apply,pointLabel_apply]
    exact MarkedScalarLabelActionsR6.point_scalar F L p psi phi Q hphi hQ d hd n c lam ⟨x,hx⟩
  · have hy : c.val*x ∉ fixedTorus phi d := by
      intro hy
      have he := (fixedTorus phi d).mul_mem ((fixedTorus phi d).inv_mem a.property) hy
      apply hx
      simpa only [a,DivisorTorusPairingR4.inclusion_val,inv_mul_cancel_left] using he
    rw [pointLabel_outside _ _ _ _ _ _ hy,pointLabel_outside _ _ _ _ _ _ hx]

variable (B : Type*) [Field B] [Finite B] [Algebra B L] [Algebra.IsAlgebraic B L]
  (theta : MulAut Lˣ) (T : ℤ) (htheta : ∀x,theta x=x^T) (hT : (T:L)=0)
  (m : ℕ) (hm : 0<m) (t : ℕ) [Finite (fixedTorus theta m)]

theorem power_points_eq (lam : ScalarLabels L phi d n) (nu : ScalarLabels L theta m t)
    (he : pointLabel L phi d n lam = pointLabel L theta m t nu)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    pointLabel L phi d n (scalarLabelPower F L p psi phi Q hphi hQ d hd n sigma lam) =
      pointLabel L theta m t (scalarLabelPower B L p psi theta T htheta hT m hm t sigma nu) := by
  funext x
  obtain ⟨y,rfl⟩ := (scalarAut L p psi sigma).surjective x
  rw [pointLabel_power,pointLabel_power,he]

theorem scalar_points_eq (lam : ScalarLabels L phi d n) (nu : ScalarLabels L theta m t)
    (he : pointLabel L phi d n lam = pointLabel L theta m t nu)
    (c : fixedTorus phi 1) (a : fixedTorus theta 1) (hca : c.val=a.val) :
    pointLabel L phi d n (scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam) =
      pointLabel L theta m t (scalarLabelAction B L p psi theta T htheta hT m hm t a nu) := by
  funext x
  obtain ⟨y,rfl⟩ := (Equiv.mulLeft c.val).surjective x
  change pointLabel L phi d n _ (c.val*y) = pointLabel L theta m t _ (c.val*y)
  rw [pointLabel_scalar,hca,pointLabel_scalar,he]

theorem return_iff_of_points (lam : ScalarLabels L phi d n) (nu : ScalarLabels L theta m t)
    (he : pointLabel L phi d n lam = pointLabel L theta m t nu)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (c : fixedTorus phi 1) (a : fixedTorus theta 1) (hca : c.val=a.val) :
    scalarLabelPower F L p psi phi Q hphi hQ d hd n sigma lam =
      scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam ↔
    scalarLabelPower B L p psi theta T htheta hT m hm t sigma nu =
      scalarLabelAction B L p psi theta T htheta hT m hm t a nu := by
  rw [← (pointLabel_injective L phi d n).eq_iff,
    ← (pointLabel_injective L theta m t).eq_iff]
  rw [power_points_eq F L p psi phi Q hphi hQ d hd n B theta T htheta hT m hm t lam nu he sigma,
    scalar_points_eq F L p psi phi Q hphi hQ d hd n B theta T htheta hT m hm t lam nu he c a hca]

theorem selftwist_iff_of_points (lam : ScalarLabels L phi d n) (nu : ScalarLabels L theta m t)
    (he : pointLabel L phi d n lam = pointLabel L theta m t nu)
    (c : fixedTorus phi 1) (a : fixedTorus theta 1) (hca : c.val=a.val) :
    scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam = lam ↔
    scalarLabelAction B L p psi theta T htheta hT m hm t a nu = nu := by
  rw [← (pointLabel_injective L phi d n).eq_iff,
    ← (pointLabel_injective L theta m t).eq_iff]
  rw [scalar_points_eq F L p psi phi Q hphi hQ d hd n B theta T htheta hT m hm t lam nu he c a hca,he]

end Feit.SourceScalarClosurePointsR6

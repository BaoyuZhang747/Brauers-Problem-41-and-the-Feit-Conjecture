import Feit.B3LinearOriginalProjectorR46

/-! The original central A2 shape is stable under the crossed HL generator.
The corrected operator commutes with every six-word polynomial by the
retained braid/cross calculation. Since the central shape commutes with the
two A2 generators, it also commutes with their longest word and hence J.
The fixed-shape premise needed by literal corner selection is an output. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalShapeStabilityR49
open B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  (a b j : Aˣ) (hbraid : a*b*a=b*a*b)
  (hja : j*a=b*j) (hjb : j*b=a*j)
  (p : A) (coeff : Fin 6 → K)
  (hpoly : p=∑ k, coeff k • word (a : A) (b : A) k)

include hbraid hja hjb hpoly in
theorem shape_commutes_corrected : Commute p ((corrected a b j : Aˣ) : A) := by
  rw [hpoly]
  exact (Commute.sum_right Finset.univ _ _ (fun k _ =>
    (corrected_commutes_word a b j hbraid hja hjb k).smul_right (coeff k))).symm

include hbraid hja hjb hpoly in
theorem shape_commutes_crossed
    (ha : Commute p (a : A)) (hb : Commute p (b : A)) : Commute p (j : A) := by
  have hl : Commute p ((longest a b : Aˣ) : A) :=
    (ha.mul_right hb).mul_right ha
  have hc := shape_commutes_corrected a b j hbraid hja hjb p coeff hpoly
  have hprod : ((longest a b : Aˣ) : A) * ((corrected a b j : Aˣ) : A)=(j : A) := by
    change ((longest a b * ((longest a b)⁻¹*j) : Aˣ) : A)=(j : A)
    rw [mul_inv_cancel_left]
  simpa only [hprod] using hl.mul_right hc

set_option pp.maxSteps 20000 in
#check shape_commutes_crossed
end Feit.B3LinearOriginalShapeStabilityR49

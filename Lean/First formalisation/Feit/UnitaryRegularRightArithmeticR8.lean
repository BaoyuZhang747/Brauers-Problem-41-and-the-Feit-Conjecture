import Feit.UnitaryPreferredFieldQuotientR8
import Feit.StandardUnitaryRegularWordR8

/-! Exact right-coordinate and field-quotient arithmetic of literal
corrected GU words. Left GU matrices are retained throughout: no relation
among full corrected words is inferred from a relation of their right parts. -/
noncomputable section
open scoped Classical
namespace Feit.UnitaryRegularRightArithmeticR8
open CenteredStandardUnitaryGroupR3 StandardUnitaryRegularExtensionR8
open UnitaryPreferredFieldQuotientR8
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def rightHom : Extension F K hquad n p→*(K≃ₐ[ZMod p]K) := SemidirectProduct.rightHom

def fieldProjection (f : ℕ) : Extension F K hquad n p→*FieldGroup F K hquad p f :=
  (quotientMap F K hquad p f).comp (rightHom F K hquad n p)

theorem fieldProjection_kernel (f : ℕ) : (fieldProjection F K hquad n p f).ker=
    (Subgroup.zpowers (prime F K hquad p^f)).comap (rightHom F K hquad n p) := by
  rw [fieldProjection,←MonoidHom.comap_ker,quotient_kernel]

theorem fieldProjection_eq_one_iff (f : ℕ) (x : Extension F K hquad n p) :
    fieldProjection F K hquad n p f x=1 ↔
      rightHom F K hquad n p x∈Subgroup.zpowers (prime F K hquad p^f) := by
  change x∈(fieldProjection F K hquad n p f).ker ↔ _
  rw [fieldProjection_kernel]
  rfl

theorem word_right (g : standardGU F K hquad n) (f d k : ℕ) :
    rightHom F K hquad n p (StandardUnitaryRegularWordR8.word F K hquad n p g f d k)=
      (prime F K hquad p^f)^d*prime F K hquad p^k := rfl

theorem fieldProjection_word (g : standardGU F K hquad n) (f d k : ℕ) :
    fieldProjection F K hquad n p f (StandardUnitaryRegularWordR8.word F K hquad n p g f d k)=
      primeClass F K hquad p f^k := by
  change quotientMap F K hquad p f
    ((prime F K hquad p^f)^d*prime F K hquad p^k)=_
  rw [map_mul,map_pow,quotient_graph,one_pow,one_mul,map_pow]
  rfl

theorem right_commute (x y : Extension F K hquad n p) :
    Commute (rightHom F K hquad n p x) (rightHom F K hquad n p y) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : CommGroup (K≃ₐ[ZMod p]K) := IsCyclic.commGroup
  exact Commute.all _ _

variable (f : ℕ) (hq : Nat.card F=p^f)

include hq in
theorem right_graph_square (z : standardGU F K hquad n) :
    (rightHom F K hquad n p (StandardUnitaryRegularWordR8.word F K hquad n p z f 1 0))^2=1 := by
  rw [word_right,pow_one,pow_zero,mul_one]
  exact (graph_order F K hquad p f hq) ▸ pow_orderOf_eq_one (prime F K hquad p^f)

theorem right_root_power (g z : standardGU F K hquad n) (r0 : ℕ) (hrdiv : r0∣f) :
    (rightHom F K hquad n p
      (StandardUnitaryRegularWordR8.word F K hquad n p g f 0 (f/r0)))^r0=
        rightHom F K hquad n p (StandardUnitaryRegularWordR8.word F K hquad n p z f 1 0) := by
  rw [word_right,word_right,pow_zero,one_mul,pow_one,pow_zero,mul_one,←pow_mul,Nat.div_mul_cancel hrdiv]

include hq in
theorem canonical_image_word (H : Subgroup (FieldGroup F K hquad p f))
    (g : standardGU F K hquad n) :
    0<f/Nat.card H ∧ Nat.card H∣f ∧
    fieldProjection F K hquad n p f
      (StandardUnitaryRegularWordR8.word F K hquad n p g f 0 (f/Nat.card H))∈H ∧
    orderOf (fieldProjection F K hquad n p f
      (StandardUnitaryRegularWordR8.word F K hquad n p g f 0 (f/Nat.card H)))=Nat.card H ∧
    H=Subgroup.zpowers (fieldProjection F K hquad n p f
      (StandardUnitaryRegularWordR8.word F K hquad n p g f 0 (f/Nat.card H))) := by
  rw [fieldProjection_word]
  exact canonical_subgroup F K hquad p f hq H

include hq in
theorem projected_root_order (g : standardGU F K hquad n) (r0 : ℕ) (hrdiv : r0∣f) :
    orderOf (fieldProjection F K hquad n p f
      (StandardUnitaryRegularWordR8.word F K hquad n p g f 0 (f/r0)))=r0 := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  rw [fieldProjection_word,orderOf_pow,primeClass_order F K hquad p f hq,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hrdiv)]
  exact Nat.div_div_self hrdiv (Nat.ne_of_gt (field_degree_pos F p f hq))

end Feit.UnitaryRegularRightArithmeticR8

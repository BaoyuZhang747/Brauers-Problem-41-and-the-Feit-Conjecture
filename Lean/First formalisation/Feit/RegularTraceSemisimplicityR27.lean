import Feit.RegularTraceSpecializationR27
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Artinian.Ring

/-! The actual group-algebra regular trace form is nondegenerate in
characteristic zero. For a finite algebra over a field, nondegeneracy of the
same regular trace form kills its actual Jacobson radical. These two steps
feed the original Hecke specialization; no splitness or simple label is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.RegularTraceSemisimplicityR27
open RegularTraceSpecializationR27

section GroupAlgebra
variable (K W : Type*) [Field K] [CharZero K] [Group W] [Fintype W]

theorem group_regularTrace (x : MonoidAlgebra K W) :
    regularTrace K (MonoidAlgebra K W) x =
      (Fintype.card W : K) * x.coeff 1 := by
  classical
  let b := MonoidAlgebra.basis W K
  have hd (w : W) :
      LinearMap.toMatrix b b (Algebra.lmul K (MonoidAlgebra K W) x) w w =
        x.coeff 1 := by
    rw [LinearMap.toMatrix_apply]
    change (x * MonoidAlgebra.single w 1).coeff w = x.coeff 1
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_inv_cancel, mul_one]
  rw [regularTrace_apply, LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace, Matrix.diag_apply, hd, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem group_regularTraceForm_nondegenerate :
    (regularTraceForm K (MonoidAlgebra K W)).Nondegenerate := by
  have hcard : (Fintype.card W : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro x hx
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    have h : regularTrace K (MonoidAlgebra K W)
        (x * MonoidAlgebra.single g⁻¹ 1) = 0 :=
      (regularTrace_apply K _ _).trans
        ((regularTraceForm_apply K _ x _).symm.trans (hx _))
    rw [group_regularTrace, MonoidAlgebra.coeff_mul_single_apply,
      inv_inv, one_mul, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left hcard
  · intro y hy
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    have h : regularTrace K (MonoidAlgebra K W)
        (MonoidAlgebra.single g⁻¹ 1 * y) = 0 :=
      (regularTrace_apply K _ _).trans
        ((regularTraceForm_apply K _ _ y).symm.trans (hy _))
    rw [group_regularTrace, MonoidAlgebra.coeff_single_mul_apply,
      inv_inv, mul_one, one_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hcard
end GroupAlgebra

section Radical
variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]

theorem jacobson_eq_bot_of_regularTraceForm
    (h : (regularTraceForm K A).Nondegenerate) : Ring.jacobson A = ⊥ := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson A))
  have hnil (x : A) (hx : x ∈ Ring.jacobson A) : IsNilpotent x := by
    refine ⟨n, ?_⟩
    have hp := Ideal.pow_mem_pow hx n
    simpa [hn] using hp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  apply h.1 x
  intro y
  change LinearMap.trace K A (Algebra.lmul K A (x * y)) = 0
  have hxy := hnil (x * y) ((Ring.jacobson A).mul_mem_right y hx)
  exact (LinearMap.isNilpotent_trace_of_isNilpotent
    (hxy.map (Algebra.lmul K A))).eq_zero

theorem isSemisimple_of_regularTraceForm
    (h : (regularTraceForm K A).Nondegenerate) : IsSemisimpleRing A := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    (jacobson_eq_bot_of_regularTraceForm K A h)
end Radical

end Feit.RegularTraceSemisimplicityR27

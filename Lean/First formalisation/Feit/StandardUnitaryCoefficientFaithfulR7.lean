import Feit.FiniteFieldLargeSubgroupRigidityR7
import Feit.StandardUnitaryGraphNonInnerR7
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Actual coefficient automorphisms of SU are faithful modulo GU
conjugation. The trace of a determinant-one diagonal pair forces a norm-one
generator to be fixed or inverted. The large-subgroup equalizer argument
then identifies the field map as identity or quadratic conjugation; the
latter is excluded by the proved graph obstruction. No additional finite
field-generation or outer-faithfulness hypothesis is introduced. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryCoefficientFaithfulR7
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryAbsoluteCommutantR6
open StandardSpecialUnitaryAutomorphismsR3 QuadraticFiniteFieldTraceOneR2
open StandardUnitaryOuterFactorsR7 SourceUnitaryActionOuterR7

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

theorem pairDiagonal_trace (i j : Fin n) (hij : i≠j) (z : normOneUnits F K hquad) :
    Matrix.trace (pairDiagonal F K hquad n i j z).val.val=
      (n:K)+((z.val:K)-1)+(((z.val:K)⁻¹)-1) := by
  rw [pairDiagonal_val,Matrix.trace_diagonal]
  have he : (fun t : Fin n => (if t=i then (z.val:K) else 1)*
      (if t=j then ((z.val⁻¹:Kˣ):K) else 1))=
      fun t => 1+(if t=i then (z.val:K)-1 else 0)+(if t=j then (z.val:K)⁻¹-1 else 0) := by
    funext t
    by_cases hi : t=i
    · subst t
      simp [hij]
    · by_cases hj : t=j
      · subst t
        simp [hi]
      · simp [hi,hj]
  rw [he]
  simp only [Finset.sum_add_distrib]
  simp

theorem normOne_fixed_or_inverse_of_conjugation (hn : 2≤n)
    (tau : K ≃+* K) (B : standardGU F K hquad n)
    (h : coefficientAutomorphism F K hquad n tau=conjugation F K hquad n B)
    (z : normOneUnits F K hquad) :
    tau (z.val:K)=(z.val:K) ∨ tau (z.val:K)=(z.val:K)⁻¹ := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i≠j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
  have he := congrArg (fun u : standardSU F K hquad n => Matrix.trace u.val.val)
    (DFunLike.congr_fun h (pairDiagonal F K hquad n i j z))
  change Matrix.trace ((pairDiagonal F K hquad n i j z).val.val.map tau)=
    Matrix.trace (B.val.val*(pairDiagonal F K hquad n i j z).val.val*B.val.inv) at he
  have hconj : Matrix.trace (B.val.val*(pairDiagonal F K hquad n i j z).val.val*B.val.inv)=
      Matrix.trace (pairDiagonal F K hquad n i j z).val.val :=
    Matrix.trace_units_conj B.val (pairDiagonal F K hquad n i j z).val.val
  rw [←AddMonoidHom.map_trace,hconj,pairDiagonal_trace F K hquad n i j hij z] at he
  simp only [map_add,map_sub,map_natCast,map_one,map_inv₀] at he
  have hsum : tau (z.val:K)+(tau (z.val:K))⁻¹=(z.val:K)+(z.val:K)⁻¹ := by
    linear_combination he
  have hz : (z.val:K)≠0 := z.val.ne_zero
  have ht : tau (z.val:K)≠0 := fun he => hz (tau.injective (he.trans tau.map_zero.symm))
  have hp : (tau (z.val:K)-(z.val:K))*(tau (z.val:K)-(z.val:K)⁻¹)=0 := by
    calc
      (tau (z.val:K)-(z.val:K))*(tau (z.val:K)-(z.val:K)⁻¹)=
          tau (z.val:K)*(tau (z.val:K)+(tau (z.val:K))⁻¹-
            ((z.val:K)+(z.val:K)⁻¹)) := by field_simp [hz,ht] <;> ring
      _=0 := by rw [hsum,sub_self,mul_zero]
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

theorem coefficients_identity_or_quadratic_of_conjugation (hn : 2≤n)
    (tau : K ≃+* K) (B : standardGU F K hquad n)
    (h : coefficientAutomorphism F K hquad n tau=conjugation F K hquad n B) :
    tau=RingEquiv.refl K ∨ tau=(sigma F K hquad).toRingEquiv := by
  let : Finite K := finite_extension F K hquad
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α:=normOneUnits F K hquad)
  rcases normOne_fixed_or_inverse_of_conjugation F K hquad n hn tau B h z with he|he
  · left
    have hr := FiniteFieldLargeSubgroupRigidityR7.eq_of_normOne_generator K K F hquad z hz
      tau.toRingHom (RingHom.id K) he
    apply RingEquiv.ext
    exact RingHom.congr_fun hr
  · right
    have hs : sigma F K hquad (z.val:K)=(z.val:K)⁻¹ := by
      have hm := (mem_normOneUnits F K hquad z.val).mp z.property
      apply mul_right_cancel₀ z.val.ne_zero
      rw [hm,inv_mul_cancel₀ z.val.ne_zero]
    have hr := FiniteFieldLargeSubgroupRigidityR7.eq_of_normOne_generator K K F hquad z hz
      tau.toRingHom (sigma F K hquad).toRingHom (he.trans hs.symm)
    apply RingEquiv.ext
    exact RingHom.congr_fun hr

theorem coefficients_eq_refl_of_conjugation (hn : 3≤n)
    (tau : K ≃+* K) (B : standardGU F K hquad n)
    (h : coefficientAutomorphism F K hquad n tau=conjugation F K hquad n B) :
    tau=RingEquiv.refl K := by
  rcases coefficients_identity_or_quadratic_of_conjugation F K hquad n (by omega) tau B h with ht|ht
  · exact ht
  · rw [ht] at h
    exact False.elim (StandardUnitaryGraphNonInnerR7.graph_ne_conjugation F K hquad n hn B h)

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem coefficients_projection_eq_one_iff (hn : 3≤n) (tau : K ≃+* K) :
    projection F K hquad n (coefficientAutomorphism F K hquad n tau)=1 ↔ tau=RingEquiv.refl K := by
  constructor
  · intro he
    have hm : coefficientAutomorphism F K hquad n tau∈(projection F K hquad n).ker := he
    rw [StandardUnitaryStabilizerImageR7.projection_kernel F K hquad n hKL hn] at hm
    obtain ⟨B,hB⟩ := hm
    exact coefficients_eq_refl_of_conjugation F K hquad n hn tau B hB.symm
  · rintro rfl
    rw [coefficients_refl,map_one]

include hKL in
theorem coefficients_projection_injective (hn : 3≤n) :
    Function.Injective (fun tau : K ≃+* K =>
      projection F K hquad n (coefficientAutomorphism F K hquad n tau)) := by
  intro tau upsilon he
  change projection F K hquad n (coefficientAutomorphism F K hquad n tau)=
    projection F K hquad n (coefficientAutomorphism F K hquad n upsilon) at he
  have ht : projection F K hquad n
      (coefficientAutomorphism F K hquad n (upsilon.symm.trans tau))=1 := by
    rw [←coefficients_comp,←coefficients_inv,map_mul,map_inv,he,mul_inv_cancel]
  have hid := (coefficients_projection_eq_one_iff F K hquad n hKL hn _).mp ht
  apply RingEquiv.ext
  intro a
  have hv := congrArg (fun t : K ≃+* K => t (upsilon a)) hid
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply,RingEquiv.refl_apply] using hv

end Feit.StandardUnitaryCoefficientFaithfulR7

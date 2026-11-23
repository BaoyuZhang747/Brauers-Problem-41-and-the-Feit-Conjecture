import Feit.SpecialLinearGraphNonInnerR7
import Feit.StandardLinearStabilizerImageR7

/-! Actual field automorphisms remain faithful modulo GL conjugation.
The matrix argument uses only parameter-one transvections, followed by one
arbitrary-parameter entry. A graph-field word cannot be GL conjugation.
Only the final outer-quotient statements use the existing classification
input to identify the normal-closure denominator with actual conjugations. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearCoefficientFaithfulR7
open Matrix StandardLinearOuterFactorsR7 StandardLinearStabilizerImageR7

variable (F I : Type) [Field F] [Fintype I] [DecidableEq I]

theorem coefficients_transvection (tau : F ≃+* F) (i j : I) (hij : i≠j) (a : F) :
    LinearCoefficientAutomorphismsR3.specialLinear tau
      (SpecialLinearGroup.transvection hij a)=SpecialLinearGroup.transvection hij (tau a) := by
  apply Subtype.ext
  change tau.toRingHom.mapMatrix (1+Matrix.single i j a)=1+Matrix.single i j (tau a)
  rw [map_add,map_one]
  change 1+(Matrix.single i j a).map tau=1+Matrix.single i j (tau a)
  rw [Matrix.map_single]

theorem conjugator_scalar (tau : F ≃+* F) (B : GeneralLinearGroup I F)
    (h : (LinearCoefficientAutomorphismsR3.specialLinear tau : MulAut (SpecialLinearGroup I F))=
      LinearMatrixConjugationR3.specialLinear B) :
    ∃ c : F,B.val=Matrix.scalar I c := by
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_of_commute_single (M:=B.val) (by
    intro i j hij
    let u : SpecialLinearGroup I F := SpecialLinearGroup.transvection hij (1:F)
    have hu : LinearCoefficientAutomorphismsR3.specialLinear tau u=u := by
      simpa only [map_one] using coefficients_transvection F I tau i j hij (1:F)
    have he := congrArg SpecialLinearGroup.toGL (DFunLike.congr_fun h u)
    rw [hu,LinearMatrixConjugationR3.toGL_specialLinear] at he
    have he' := congrArg (fun C : GeneralLinearGroup I F => C.val)
      ((eq_mul_inv_iff_mul_eq).mp he)
    change Matrix.transvection i j (1:F)*B.val=B.val*Matrix.transvection i j (1:F) at he'
    change Matrix.single i j (1:F)*B.val=B.val*Matrix.single i j (1:F)
    simpa [Matrix.transvection,mul_add,add_mul] using he')
  exact ⟨c,hc.symm⟩

theorem coefficients_eq_refl_of_conjugation (hn : 2≤Fintype.card I)
    (tau : F ≃+* F) (B : GeneralLinearGroup I F)
    (h : (LinearCoefficientAutomorphismsR3.specialLinear tau : MulAut (SpecialLinearGroup I F))=
      LinearMatrixConjugationR3.specialLinear B) : tau=RingEquiv.refl F := by
  obtain ⟨c,hc⟩ := conjugator_scalar F I tau B h
  have hfix : ∀u : SpecialLinearGroup I F,LinearCoefficientAutomorphismsR3.specialLinear tau u=u := by
    intro u
    rw [h]
    apply Subtype.ext
    change B.val*u.val*B.inv=u.val
    have hcomm : B.val*u.val=u.val*B.val := by
      rw [hc]
      exact Matrix.scalar_comm c (Commute.all c) u.val
    rw [hcomm,mul_assoc,B.val_inv,mul_one]
  let E := Fintype.equivFin I
  let i : I := E.symm ⟨0,by omega⟩
  let j : I := E.symm ⟨1,by omega⟩
  have hij : i≠j := by
    intro he
    have hv := congrArg (fun x : I => (E x).val) he
    simp only [i,j,Equiv.apply_symm_apply] at hv
    omega
  apply RingEquiv.ext
  intro a
  have he := congrArg (fun u : SpecialLinearGroup I F => u.val i j)
    (hfix (SpecialLinearGroup.transvection hij a))
  rw [coefficients_transvection] at he
  simpa [SpecialLinearGroup.transvection,Matrix.transvection,hij] using he

theorem graph_coefficients_ne_conjugation (hn : 3≤Fintype.card I)
    (tau : F ≃+* F) (B : GeneralLinearGroup I F) :
    StandardLinearAutomorphismsR3.graph F I*LinearCoefficientAutomorphismsR3.specialLinear tau≠
      LinearMatrixConjugationR3.specialLinear B := by
  intro h
  apply SpecialLinearGraphNonInnerR7.no_invertible_invariant_matrix I F hn B
  intro i j hij
  let u : SpecialLinearGroup I F := SpecialLinearGroup.transvection hij.symm (1:F)
  have hu : LinearCoefficientAutomorphismsR3.specialLinear tau u=u := by
    simpa only [map_one] using coefficients_transvection F I tau j i hij.symm (1:F)
  have he := congrArg SpecialLinearGroup.toGL (DFunLike.congr_fun h u)
  change SpecialLinearGroup.toGL (StandardLinearAutomorphismsR3.graph F I
    (LinearCoefficientAutomorphismsR3.specialLinear tau u))=_ at he
  rw [hu,StandardLinearAutomorphismsR3.toGL_graph,LinearMatrixConjugationR3.toGL_specialLinear] at he
  have hg := SpecialLinearGraphNonInnerR7.gram_of_graph_conjugation I F B u he
  change (Matrix.transvection j i (1:F)).transpose*B.val*Matrix.transvection j i (1:F)=B.val at hg
  rw [SpecialLinearGraphNonInnerR7.transpose_transvection] at hg
  rw [SpecialLinearGraphNonInnerR7.transpose_transvection]
  exact hg

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Finite F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

include p hKL in
theorem coefficients_projection_eq_one_iff (hn : 3≤Fintype.card I) (tau : F ≃+* F) :
    projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau)=1 ↔ tau=RingEquiv.refl F := by
  constructor
  · intro he
    have hm : LinearCoefficientAutomorphismsR3.specialLinear tau∈(projection F I).ker := he
    rw [projection_kernel F I p hKL hn] at hm
    obtain ⟨B,hB⟩ := hm
    exact coefficients_eq_refl_of_conjugation F I (by omega) tau B hB.symm
  · rintro rfl
    rw [coefficients_refl,map_one]

include p hKL in
theorem coefficients_projection_injective (hn : 3≤Fintype.card I) :
    Function.Injective (fun tau : F ≃+* F =>
      projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau)) := by
  intro tau sigma he
  change projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau)=
    projection F I (LinearCoefficientAutomorphismsR3.specialLinear sigma) at he
  have ht : projection F I
      (LinearCoefficientAutomorphismsR3.specialLinear (sigma.symm.trans tau))=1 := by
    rw [←coefficients_comp,←coefficients_inv,map_mul,map_inv,he,mul_inv_cancel]
  have hid := (coefficients_projection_eq_one_iff F I p hKL hn _).mp ht
  apply RingEquiv.ext
  intro a
  have hv := congrArg (fun t : F ≃+* F => t (sigma a)) hid
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply,RingEquiv.refl_apply] using hv

include p hKL in
theorem graph_coefficients_projection_ne_one (hn : 3≤Fintype.card I) (tau : F ≃+* F) :
    projection F I (StandardLinearAutomorphismsR3.graph F I*
      LinearCoefficientAutomorphismsR3.specialLinear tau)≠1 := by
  intro he
  have hm : StandardLinearAutomorphismsR3.graph F I*
      LinearCoefficientAutomorphismsR3.specialLinear tau∈(projection F I).ker := he
  rw [projection_kernel F I p hKL hn] at hm
  obtain ⟨B,hB⟩ := hm
  exact graph_coefficients_ne_conjugation F I hn tau B hB.symm

include p hKL in
theorem graph_coefficients_projection_ne_coefficients (hn : 3≤Fintype.card I)
    (tau sigma : F ≃+* F) :
    projection F I (StandardLinearAutomorphismsR3.graph F I*
      LinearCoefficientAutomorphismsR3.specialLinear tau)≠
        projection F I (LinearCoefficientAutomorphismsR3.specialLinear sigma) := by
  intro he
  apply graph_coefficients_projection_ne_one F I p hKL hn (sigma.symm.trans tau)
  rw [←coefficients_comp,←coefficients_inv,←mul_assoc,map_mul,map_inv,he,mul_inv_cancel]

end Feit.StandardLinearCoefficientFaithfulR7

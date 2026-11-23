import Feit.StandardLinearAutomorphismsR3
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Fintype.EquivFin

/-! In dimension at least three, no nonzero bilinear-form matrix is
preserved by every elementary SL transvection. Consequently the literal
inverse-transpose automorphism of SL is not conjugation by any GL matrix.
This includes characteristic two and uses no automorphism classification. -/

noncomputable section
open scoped Classical
namespace Feit.SpecialLinearGraphNonInnerR7
open Matrix

variable (I K : Type) [Fintype I] [DecidableEq I] [Field K]

theorem exists_third_index (hn : 3≤Fintype.card I) (j k : I) :
    ∃ i : I, i≠j ∧ i≠k := by
  let E := Fintype.equivFin I
  obtain ⟨i,hij,hik⟩ := Fin.exists_ne_and_ne_of_two_lt (E j) (E k) (by omega)
  refine ⟨E.symm i,?_,?_⟩
  · intro h
    apply hij
    simpa only [Equiv.apply_symm_apply] using congrArg E h
  · intro h
    apply hik
    simpa only [Equiv.apply_symm_apply] using congrArg E h

theorem transpose_transvection (i j : I) :
    (Matrix.transvection i j (1:K)).transpose=Matrix.transvection j i (1:K) := by
  simp [Matrix.transvection]

theorem invariant_matrix_eq_zero (hn : 3≤Fintype.card I) (B : Matrix I I K)
    (hB : ∀ i j : I, i≠j →
      Matrix.transvection i j (1:K)*B*(Matrix.transvection i j (1:K)).transpose=B) :
    B=0 := by
  ext j k
  obtain ⟨i,hij,hik⟩ := exists_third_index I hn j k
  have h := congrArg (fun M : Matrix I I K => M i k) (hB i j hij)
  rw [transpose_transvection,
    Matrix.mul_transvection_apply_of_ne j i i k hik.symm,
    Matrix.transvection_mul_apply_same,one_mul] at h
  exact add_left_cancel (h.trans (add_zero (B i k)).symm)

theorem no_invertible_invariant_matrix (hn : 3≤Fintype.card I)
    (B : GeneralLinearGroup I K) :
    ¬ (∀ i j : I, i≠j →
      Matrix.transvection i j (1:K)*B.val*(Matrix.transvection i j (1:K)).transpose=B.val) := by
  intro hB
  have hz := invariant_matrix_eq_zero I K hn B.val hB
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
  have h1 : (1:Matrix I I K)=0 := by
    calc
      1=B.val*B.inv := B.val_inv.symm
      _=0 := by rw [hz,zero_mul]
  have hc := congrArg (fun M : Matrix I I K => M i i) h1
  exact (one_ne_zero : (1:K)≠0) (by simpa using hc)

theorem gram_of_graph_conjugation (B : GeneralLinearGroup I K)
    (g : SpecialLinearGroup I K)
    (hg : MatrixGraphFrobeniusR3.inverseTranspose (SpecialLinearGroup.toGL g)=
      B*SpecialLinearGroup.toGL g*B⁻¹) :
    g.val.transpose*B.val*g.val=B.val := by
  have hc : MatrixGraphFrobeniusR3.coefficients (RingEquiv.refl K)
      (SpecialLinearGroup.toGL g)=SpecialLinearGroup.toGL g := Units.ext rfl
  have hfix : MatrixGraphFrobeniusR3.twisted (RingEquiv.refl K) B
      (SpecialLinearGroup.toGL g)=SpecialLinearGroup.toGL g := by
    rw [MatrixGraphFrobeniusR3.twisted_apply,hc,hg]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  have hgram := (MatrixGraphFrobeniusR3.twisted_fixed_iff_gram
    (RingEquiv.refl K) B (SpecialLinearGroup.toGL g)).mp hfix
  exact hgram

theorem graph_ne_conjugation (hn : 3≤Fintype.card I) (B : GeneralLinearGroup I K) :
    StandardLinearAutomorphismsR3.graph K I≠LinearMatrixConjugationR3.specialLinear B := by
  intro h
  apply no_invertible_invariant_matrix I K hn B
  intro i j hij
  let g : SpecialLinearGroup I K := SpecialLinearGroup.transvection hij.symm (1:K)
  have hg := congrArg SpecialLinearGroup.toGL (DFunLike.congr_fun h g)
  rw [StandardLinearAutomorphismsR3.toGL_graph,
    LinearMatrixConjugationR3.toGL_specialLinear] at hg
  have hgram := gram_of_graph_conjugation I K B g hg
  change (Matrix.transvection j i (1:K)).transpose*B.val*
    Matrix.transvection j i (1:K)=B.val at hgram
  rw [transpose_transvection] at hgram
  rw [transpose_transvection]
  exact hgram

theorem graph_not_in_conjugation_range (hn : 3≤Fintype.card I) :
    ¬ ∃ B : GeneralLinearGroup I K,
      LinearMatrixConjugationR3.specialLinear B=StandardLinearAutomorphismsR3.graph K I := by
  rintro ⟨B,hB⟩
  exact graph_ne_conjugation I K hn B hB.symm

end Feit.SpecialLinearGraphNonInnerR7

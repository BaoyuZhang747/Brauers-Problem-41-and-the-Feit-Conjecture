import Feit.StandardUnitaryAbsoluteCommutantR6
import Feit.StandardUnitaryStabilizerImageR7
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! The actual inverse-transpose automorphism of standard SU is not GU
conjugation in dimension at least three. Determinant-one pair diagonals
annihilate every entry of an invariant bilinear matrix. The diagonal entries
use a norm-one scalar with z^2 != 1, derived from q+1 >= 3, so the argument
includes q=2 and characteristic two. Only the final quotient corollary uses
the existing full-automorphism classification hypotheses. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryGraphNonInnerR7
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryAbsoluteCommutantR6
open StandardUnitaryCenterScalarR6 StandardSpecialUnitaryAutomorphismsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

theorem normOne_exists_square_ne_one :
    ∃z : normOneUnits F K hquad,(z.val : K)^2≠1 := by
  by_contra! hall
  let f : normOneUnits F K hquad → rootsOfUnity 2 K :=
    fun z => ⟨z.val,(mem_rootsOfUnity' 2 z.val).mpr (hall z)⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (congrArg (fun z : rootsOfUnity 2 K => z.val) he)
  have hc : Nat.card (normOneUnits F K hquad)≤2 :=
    (Nat.card_le_card_of_injective f hf).trans (card_rootsOfUnity K 2)
  rw [FiniteFieldPowerIndexR3.normOneUnits_card] at hc
  have hq : 1<Nat.card F := Finite.one_lt_card
  omega

variable (n : ℕ)

theorem invariant_matrix_eq_zero (hn : 3≤n) (B : Matrix (Fin n) (Fin n) K)
    (hB : ∀g : standardSU F K hquad n,g.val.val.transpose*B*g.val.val=B) : B=0 := by
  obtain ⟨z,hz⟩ := normOne_exists_square_ne_one F K hquad
  have hz1 : (z.val : K)≠1 := by
    intro h
    apply hz
    rw [h,one_pow]
  ext i j
  obtain ⟨k,hki,hkj⟩ := third_index n hn i j
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j)
    (hB (pairDiagonal F K hquad n i k z))
  rw [pairDiagonal_val,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  by_cases hij : i=j
  · subst j
    simp only [ite_true,if_neg hki.symm,mul_one] at hh
    have hzB : ((z.val:K)^2-1)*B i i=0 := by
      calc
        ((z.val:K)^2-1)*B i i=(z.val:K)*B i i*(z.val:K)-B i i := by ring
        _=0 := by rw [hh,sub_self]
    exact (mul_eq_zero.mp hzB).resolve_left (sub_ne_zero.mpr hz)
  · simp only [ite_true,if_neg hki.symm,if_neg (Ne.symm hij),if_neg hkj.symm,mul_one] at hh
    have hzB : ((z.val:K)-1)*B i j=0 := by
      rw [sub_mul,one_mul,hh,sub_self]
    exact (mul_eq_zero.mp hzB).resolve_left (sub_ne_zero.mpr hz1)

theorem no_invertible_invariant_matrix (hn : 3≤n) (B : GeneralLinearGroup (Fin n) K) :
    ¬ (∀g : standardSU F K hquad n,g.val.val.transpose*B.val*g.val.val=B.val) := by
  intro hB
  have hz := invariant_matrix_eq_zero F K hquad n hn B.val hB
  have h1 : (1 : Matrix (Fin n) (Fin n) K)=0 := by
    calc
      1=B.val*B.inv := B.val_inv.symm
      _=0 := by rw [hz,zero_mul]
  let i : Fin n := ⟨0,by omega⟩
  have hc := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i i) h1
  exact (one_ne_zero : (1:K)≠0) (by simpa using hc)

theorem gram_of_graph_conjugation (B : GeneralLinearGroup (Fin n) K)
    (g : standardSU F K hquad n)
    (hg : MatrixGraphFrobeniusR3.inverseTranspose g.val=B*g.val*B⁻¹) :
    g.val.val.transpose*B.val*g.val.val=B.val := by
  have hc : MatrixGraphFrobeniusR3.coefficients (RingEquiv.refl K) g.val=g.val := Units.ext rfl
  have hfix : MatrixGraphFrobeniusR3.twisted (RingEquiv.refl K) B g.val=g.val := by
    rw [MatrixGraphFrobeniusR3.twisted_apply,hc,hg]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  exact (MatrixGraphFrobeniusR3.twisted_fixed_iff_gram (RingEquiv.refl K) B g.val).mp hfix

theorem graph_ne_conjugation (hn : 3≤n) (B : standardGU F K hquad n) :
    graph F K hquad n≠conjugation F K hquad n B := by
  intro h
  apply no_invertible_invariant_matrix F K hquad n hn B.val
  intro g
  have hg := congrArg (fun x : standardSU F K hquad n => x.val) (DFunLike.congr_fun h g)
  rw [graph_val,conjugation_val] at hg
  exact gram_of_graph_conjugation F K hquad n B.val g hg

theorem graph_not_in_conjugation_range (hn : 3≤n) :
    graph F K hquad n∉(StandardUnitaryOuterFactorsR7.conjugationHom F K hquad n).range := by
  rintro ⟨B,hB⟩
  exact graph_ne_conjugation F K hquad n hn B hB.symm

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem projection_graph_ne_one (hn : 3≤n) :
    SourceUnitaryActionOuterR7.projection F K hquad n (graph F K hquad n)≠1 := by
  intro he
  have hm : graph F K hquad n∈(SourceUnitaryActionOuterR7.projection F K hquad n).ker := he
  rw [StandardUnitaryStabilizerImageR7.projection_kernel F K hquad n hKL hn] at hm
  exact graph_not_in_conjugation_range F K hquad n hn hm

end Feit.StandardUnitaryGraphNonInnerR7

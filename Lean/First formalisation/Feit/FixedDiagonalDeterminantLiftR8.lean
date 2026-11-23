import Feit.WeightCentralizerRegularSupplementR7

/-! The actual norm lift retains its diagonal witness. It commutes with
 every diagonal source point and normalizes every literal weight centralizer
 after every coefficient-ring map, including maps to nonreduced rings. -/
noncomputable section
open scoped Classical
namespace Feit.FixedDiagonalDeterminantLiftR8
open Matrix ProjectiveDiagonalCentralizerR6 WeightCentralizerFixedDeterminantR7
open WeightCentralizerFrobeniusPowerR6 PermutationDiagonalNormR7
open WeightCentralizerRegularSupplementR7 FiniteFieldFixedMatricesR3
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem diagonal_commute (a b : I→Lˣ) :
    Commute (diagonalUnit L I a) (diagonalUnit L I b) := by
  apply Units.ext
  change Matrix.diagonal _ * Matrix.diagonal _=Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem map_mem (a : I→Lˣ) (A : Type*) [CommRing A] (f : L→+*A) (w : I→ℤ) :
    GeneralLinearGroup.map f (diagonalUnit L I a)∈GeneralLinearWeightCentralizerR6.centralizer I w A := by
  apply (GeneralLinearWeightCentralizerR6.mem_centralizer I w A _).mpr
  intro i j hij
  have hne : i≠j := fun h=>hij (congrArg w h)
  change f (Matrix.diagonal (fun i=>(a i:L)) i j)=0
  rw [Matrix.diagonal_apply_ne _ hne,map_zero]

theorem map_conjugate_mem_iff (a : I→Lˣ) (A : Type*) [CommRing A] (f : L→+*A)
    (w : I→ℤ) (x : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f (diagonalUnit L I a)*x*(GeneralLinearGroup.map f (diagonalUnit L I a))⁻¹∈
      GeneralLinearWeightCentralizerR6.centralizer I w A ↔
        x∈GeneralLinearWeightCentralizerR6.centralizer I w A := by
  let H := GeneralLinearWeightCentralizerR6.centralizer I w A
  let v := GeneralLinearGroup.map f (diagonalUnit L I a)
  have hv : v∈H := map_mem I L a A f w
  constructor
  · intro hx
    have hh := H.mul_mem (H.mul_mem (H.inv_mem hv) hx) hv
    dsimp only [v,H] at hh
    simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,mul_inv_cancel_right,inv_mul_cancel,mul_one] using hh
  · intro hx
    exact H.mul_mem (H.mul_mem hv hx) (H.inv_mem hv)

variable (F : Type*) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem exists_fixed_diagonal (e : Equiv.Perm I) (i₀ : I) (b : Bool)
    (g : GeneralLinearGroup I L)
    (hg : ambient I L e b (qFrobeniusEquiv F L) g=g) :
    ∃a : I→Lˣ, ambient I L e b (qFrobeniusEquiv F L) (diagonalUnit L I a)=diagonalUnit L I a ∧
      GeneralLinearGroup.det (diagonalUnit L I a)=GeneralLinearGroup.det g := by
  have hb : scalarAction L b (qFrobeniusEquiv F L) (GeneralLinearGroup.det g)=GeneralLinearGroup.det g :=
    (ambient_det I L e b (qFrobeniusEquiv F L) g).symm.trans (congrArg GeneralLinearGroup.det hg)
  have hNorm : Function.Surjective (FiniteTorusNormR3.norm (scalarAction L b (qFrobeniusEquiv F L)) 1 (orderOf e)) := by
    cases b
    · exact ScalarTorusNormR3.linear_norm_surjective F L 1 (orderOf e) (orderOf_pos e)
    · exact ScalarTorusNormR3.unitary_norm_surjective F L 1 (orderOf e) (orderOf_pos e)
  obtain ⟨a,ha,hd⟩ := exists_fixed_total I Lˣ e (scalarAction L b (qFrobeniusEquiv F L))
    (orderOf e) (pow_orderOf_eq_one e) i₀ hNorm (GeneralLinearGroup.det g) hb
  refine ⟨a,?_,(diagonal_det I (fun _=>0) L a).trans hd⟩
  have hh := congrArg Subtype.val (diagonal_action I (fun _=>0) L e (fun _ _=>Iff.rfl)
    b (qFrobeniusEquiv F L) a)
  rw [ha] at hh
  exact hh

end Feit.FixedDiagonalDeterminantLiftR8
import Feit.ConductorWidthUnitaryPointLines
import Feit.ConductorWidthUnitaryPointTransitive
import Feit.ConductorWidthUnitaryReverseEquiv

/-! # Faithfulness of the actual isotropic projective action

Three literal isotropic lines suffice. Fixing the two coordinate lines
and preserving the Hermitian Gram matrix forces diagonality. A third
line with every coordinate nonzero forces a scalar, hence a central
element. The already proved trivial centre then makes it the identity.
-/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def fullChart (hq : Admissible q) : AffineChart q :=
  ⟨(1, -1 / 2), by
    simp only [map_div₀, map_neg, map_one, map_ofNat]
    field_simp [two_ne_zero q hq]
    ring⟩

theorem projective_fix_all_scalar (hq : Admissible q) (g : reversingSU3 q)
    (hfix : ∀ p : ProjectivePoint q, g • p = p) :
    ∃ c : QuadraticField q, g.val.val = Matrix.scalar (Fin 3) c := by
  obtain ⟨s, hs⟩ := (projective_fix_matrix_iff q g none).mp (hfix none)
  obtain ⟨t, ht⟩ := (projective_fix_matrix_iff q g (some (zeroChart q))).mp (hfix _)
  have h00 : g.val.val 0 0 = s.val := by
    simpa [pointRepresentative, infinityVector, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using hs 0
  have h10 : g.val.val 1 0 = 0 := by
    simpa [pointRepresentative, infinityVector, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using hs 1
  have h20 : g.val.val 2 0 = 0 := by
    simpa [pointRepresentative, infinityVector, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using hs 2
  have h02 : g.val.val 0 2 = 0 := by
    simpa [pointRepresentative, chartVector, zeroChart, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using ht 0
  have h12 : g.val.val 1 2 = 0 := by
    simpa [pointRepresentative, chartVector, zeroChart, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using ht 1
  have h22 : g.val.val 2 2 = t.val := by
    simpa [pointRepresentative, chartVector, zeroChart, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using ht 2
  have hgram := ((mem_reversingSU3 q g.val).mp g.property).1
  have he (i j : Fin 3) := congrArg
    (fun M : Matrix (Fin 3) (Fin 3) (QuadraticField q) => M i j) hgram
  have h21 : g.val.val 2 1 = 0 := by
    have h : frob q s.val * g.val.val 2 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, h00, h10, h20,
        -sigma_apply] using he 0 1
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (frob q)).mpr s.ne_zero)
  have h01 : g.val.val 0 1 = 0 := by
    have h : frob q t.val * g.val.val 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, h02, h12, h22,
        -sigma_apply] using he 2 1
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (frob q)).mpr t.ne_zero)
  obtain ⟨u, hu⟩ := (projective_fix_matrix_iff q g (some (fullChart q hq))).mp (hfix _)
  have hd0 : g.val.val 0 0 = u.val := by
    have h : g.val.val 0 0 * (-1 / 2) = u.val * (-1 / 2) := by
      simpa [pointRepresentative, chartVector, fullChart, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, h01, h02] using hu 0
    exact mul_right_cancel₀ (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (two_ne_zero q hq)) h
  have hd1 : g.val.val 1 1 = u.val := by
    simpa [pointRepresentative, chartVector, fullChart, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, h10, h12] using hu 1
  have hd2 : g.val.val 2 2 = u.val := by
    simpa [pointRepresentative, chartVector, fullChart, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, h20, h21] using hu 2
  refine ⟨u.val, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar, Matrix.diagonal, hd0, hd1, hd2, h01, h02, h10, h12, h20, h21]

theorem projective_fix_all_eq_one (hq : Admissible q) (g : reversingSU3 q)
    (hfix : ∀ p : ProjectivePoint q, g • p = p) : g = 1 := by
  obtain ⟨c, hc⟩ := projective_fix_all_scalar q hq g hfix
  have hcomm (h : reversingSU3 q) : h * g = g * h := by
    apply Subtype.ext
    apply Units.ext
    change h.val.val * g.val.val = g.val.val * h.val.val
    rw [hc]
    exact (Matrix.scalar_comm c (Commute.all c) h.val.val).symm
  have hcent : reversingEquiv q g ∈ Subgroup.center (SU3 q) := by
    apply Subgroup.mem_center_iff.mpr
    intro h
    obtain ⟨x, rfl⟩ := (reversingEquiv q).surjective h
    exact ((reversingEquiv q).map_mul x g).symm.trans
      ((congrArg (reversingEquiv q) (hcomm x)).trans ((reversingEquiv q).map_mul g x))
  rw [center_eq_bot q hq] at hcent
  apply (reversingEquiv q).injective
  simpa using (Subgroup.mem_bot.mp hcent)

theorem projective_faithful (hq : Admissible q) :
    FaithfulSMul (reversingSU3 q) (ProjectivePoint q) := by
  constructor
  intro g h hgh
  have he : h⁻¹ * g = 1 := projective_fix_all_eq_one q hq _ (by
    intro p
    rw [mul_smul, hgh p, inv_smul_smul])
  exact (inv_mul_eq_one.mp he).symm

end Feit.ConductorWidthUnitaryHeisenberg

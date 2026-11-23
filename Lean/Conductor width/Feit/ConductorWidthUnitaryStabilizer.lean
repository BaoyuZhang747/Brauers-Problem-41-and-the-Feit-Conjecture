import Feit.ConductorWidthUnitaryReverse

/-! The stabilizer of an actual nonzero isotropic vector is exactly the
constructed Heisenberg group, by its matrix entries. -/
noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
variable (q : ℕ) [Fact q.Prime]

theorem reversing_stabilizer_eq_range (hq : Admissible q) :
    MulAction.stabilizer (reversingSU3 q) (infinityVector q 1) =
      (reversingHeisenberg q hq).range := by
  ext g
  constructor
  · intro hg
    have hfix := congrArg (fun v : IsotropicVector q => v.val)
      (show g • infinityVector q 1 = infinityVector q 1 from hg)
    change g.val.val.mulVec (infinityVector q 1).val = (infinityVector q 1).val at hfix
    have hc (i : Fin 3) := congrFun hfix i
    have h00 : g.val.val 0 0 = 1 := by
      simpa [reversing_smul_val, infinityVector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using hc 0
    have h10 : g.val.val 1 0 = 0 := by
      simpa [reversing_smul_val, infinityVector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using hc 1
    have h20 : g.val.val 2 0 = 0 := by
      simpa [reversing_smul_val, infinityVector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using hc 2
    have hgram := ((mem_reversingSU3 q g.val).mp g.property).1
    have hd := ((mem_reversingSU3 q g.val).mp g.property).2
    have he (i j : Fin 3) := congrArg
      (fun M : Matrix (Fin 3) (Fin 3) (QuadraticField q) => M i j) hgram
    have h21 : g.val.val 2 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, h00, h10, h20,
        -sigma_apply] using he 0 1
    have h22 : g.val.val 2 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, h00, h10, h20,
        -sigma_apply] using he 0 2
    have h11 : g.val.val 1 1 = 1 := by
      simpa [Matrix.det_fin_three, h00, h10, h20, h21, h22] using hd
    have h12 : g.val.val 1 2 = -frob q (g.val.val 0 1) := by
      have h := he 1 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, h00, h10, h20,
        h21, h22, h11, -sigma_apply] at h
      linear_combination h
    have hchart : g.val.val 0 2 + frob q (g.val.val 0 2) =
        -g.val.val 0 1 * frob q (g.val.val 0 1) := by
      have h := he 2 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, reversingGram, h00, h10, h20,
        h21, h22, h11, h12, frob_frob, -sigma_apply] at h
      linear_combination h
    obtain ⟨u, ha, hb⟩ := chart_coordinates q hq
      (⟨(g.val.val 0 1, g.val.val 0 2), hchart⟩ : AffineChart q)
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change rawMatrix q u = g.val.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rawMatrix, ha, hb, h00, h10, h20, h21, h22, h11, h12]
  · rintro ⟨u, rfl⟩
    apply Subtype.ext
    change (rawMatrix q u).mulVec (infinityVector q 1).val = (infinityVector q 1).val
    ext i
    fin_cases i <;> simp [rawMatrix, infinityVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

end Feit.ConductorWidthUnitaryHeisenberg

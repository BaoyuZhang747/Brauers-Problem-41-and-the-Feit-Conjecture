import Feit.CorrectedAutomorphismNormR6
import Feit.MatrixPermutationConjugationR3

/-! Literal wrap residual for adjacent actual matrix frames. The original
ordered norm and graph part remain explicit. No permutation commutation or
inverse Frobenius on test algebras is used. This is a matrix identity helper. -/
noncomputable section
namespace Feit.TypeAFrameWrapResidualR9
open Matrix MatrixPermutationConjugationR3 CorrectedAutomorphismNormR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
variable (W : MulAut (GeneralLinearGroup I L)) (Y : GeneralLinearGroup I L)
  (v : Equiv.Perm I) (C : ℕ → GeneralLinearGroup I L)
  (hW : W (permutationUnit L v)=permutationUnit L v)
  (hstep : ∀ n, Y * W (C n)=C (n+1) * permutationUnit L v)

include hW hstep in
/-- The forward ordered norm acts on the initial frame with the exact permutation power. -/
theorem norm_frame (n : ℕ) :
    orderedNorm W Y n * (W^n) (C 0)=C n * (permutationUnit L v)^n := by
  induction n with
  | zero => simp [orderedNorm]
  | succ n ih =>
    rw [orderedNorm_succ,pow_succ']
    change Y * W (orderedNorm W Y n) * W ((W^n) (C 0)) = _
    rw [mul_assoc,← map_mul,ih,map_mul,map_pow,hW,← mul_assoc,hstep,pow_succ']
    group

variable (Gamma F : MulAut (GeneralLinearGroup I L))
  (S : GeneralLinearGroup I L) (E : Equiv.Perm I) (n : ℕ)
  (hGamma : Gamma (permutationUnit L v)=permutationUnit L v)
  (hnorm : orderedNorm W Y (n+1)=S)
  (hpower : W^(n+1)=Gamma*F)
  (hF : F (C 0)=C 0 * permutationUnit L E)

include hW hstep hGamma hnorm hpower hF in
/-- The graph-adjusted last arrow has the literal wrap permutation, in its actual order. -/
theorem wrap_residual :
    (C 0)⁻¹ * Gamma.symm (S⁻¹ * Y) * Gamma.symm (W (C n)) =
      permutationUnit L (E * (v^n)⁻¹) := by
  have h := norm_frame I L W Y v C hW hstep (n+1)
  rw [hnorm,hpower] at h
  change S * Gamma (F (C 0))=C (n+1) * (permutationUnit L v)^(n+1) at h
  have hprod : S * Gamma (F (C 0))=Y * W (C n) * (permutationUnit L v)^n := by
    rw [pow_succ'] at h
    rw [hstep]
    simpa only [mul_assoc] using h
  have hcore : S⁻¹ * Y * W (C n)=
      Gamma (F (C 0)) * ((permutationUnit L v)^n)⁻¹ := by
    calc
      _ = S⁻¹ * (Y * W (C n) * (permutationUnit L v)^n) *
          ((permutationUnit L v)^n)⁻¹ := by group
      _ = _ := by rw [← hprod]; group
  have hGammaInv : Gamma.symm (permutationUnit L v)=permutationUnit L v := by
    calc
      _ = Gamma.symm (Gamma (permutationUnit L v)) := congrArg Gamma.symm hGamma.symm
      _ = _ := Gamma.symm_apply_apply _
  have hperm : permutationUnit L (E * (v^n)⁻¹)=
      permutationUnit L E * ((permutationUnit L v)^n)⁻¹ := by
    simp only [permutationUnit,map_mul,map_inv,map_pow]
  rw [hperm]
  calc
    _ = (C 0)⁻¹ * Gamma.symm (S⁻¹ * Y * W (C n)) := by simp only [map_mul,mul_assoc]
    _ = _ := by
      rw [hcore,map_mul,map_inv,map_pow,hGammaInv,MulEquiv.symm_apply_apply,hF]
      group

end Feit.TypeAFrameWrapResidualR9

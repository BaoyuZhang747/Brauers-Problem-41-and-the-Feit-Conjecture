import Feit.TypeARecursiveLeviFramesR9
import Feit.TypeAMonomialTorusBaseChangeR9

/-! The actual forward recursive Levi frames give torus-chart equations over
every coefficient algebra. Both the normalized Levi word and the original
selected arrow are retained. No wrap or paired-source input is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeARecursiveLeviChartsR9
open Matrix MatrixPermutationConjugationR3 GeneralLinearWeightCentralizerR6
open TypeARecursiveLeviFramesR9 TypeAMonomialTorusBaseChangeR9
open TypeAMonomialTorusChartsR9 ClassicalConcreteTorusBaseChangeR8
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
  (w : I → ℤ) (v : Equiv.Perm I)
  (hv : ∀ i j, w (v i)=w (v j) ↔ w i=w j)
  (b : Bool) (R : centralizer I w L)
local notation "f" => iterateFrobeniusEquiv L p k
local notation "H" => frame I L w v hv b (iterateFrobeniusEquiv L p k) R
variable (A : Type) [CommRing A] [Algebra L A]

/-- The normalized SAME-Levi arrow transports each actual recursive chart. -/
theorem internal_chart (n : ℕ) (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A) R.val *
      TypeATorusForwardConjugationR8.matrixWord L I p k b v A
        (GeneralLinearGroup.map (algebraMap L A) (H n).val * diagonalUnit A I t *
          (GeneralLinearGroup.map (algebraMap L A) (H n).val)⁻¹) *
      (GeneralLinearGroup.map (algebraMap L A) R.val)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) (H (n+1)).val *
      diagonalUnit A I (diagonalAction I A
        (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b v t) *
      (GeneralLinearGroup.map (algebraMap L A) (H (n+1)).val)⁻¹ := by
  have hd : diagonalUnit L I (fun _ => (1:Lˣ))=1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  have hp : permutationUnit L (1:Equiv.Perm I)=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits)
  have hr : (H (n+1)).val⁻¹ * R.val *
      MatrixSemilinearBaseChangeR8.frobenius I L (iterateFrobeniusEquiv L p k).toRingHom b v (H n).val =
        diagonalUnit L I (fun _ => (1:Lˣ)) * permutationUnit L (1:Equiv.Perm I) := by
    simpa only [hd,hp,mul_one] using internal_residual I L w v hv b f R n
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A
      (algebraMap L A x)=algebraMap L A (f x) :=
    (map_pow (algebraMap L A) x (p^k)).symm
  have h := base_chart I L (iterateFrobeniusEquiv L p k).toRingHom b v 1 R.val (H n).val (H (n+1)).val
    (fun _ => (1:Lˣ)) hr A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) hf t
  simpa only [TypeATorusForwardConjugationR8.matrixWord,one_mul] using h

variable (C0 Y : GeneralLinearGroup I L)
  (hC0 : C0⁻¹ * Y * MatrixSemilinearBaseChangeR8.word I L
    (iterateFrobeniusEquiv L p k).toRingHom b C0 = R.val * permutationUnit L v)
local notation "C" => chartFrame I L w v hv b (iterateFrobeniusEquiv L p k) R C0

include hC0 in
/-- The original selected arrow has the same all-algebra chart coordinates. -/
theorem selected_chart (n : ℕ) (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A) Y *
      TypeATorusForwardConjugationR8.matrixWord L I p k b 1 A
        (GeneralLinearGroup.map (algebraMap L A) (C n) * diagonalUnit A I t *
          (GeneralLinearGroup.map (algebraMap L A) (C n))⁻¹) *
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) (C (n+1)) *
      diagonalUnit A I (diagonalAction I A
        (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b v t) *
      (GeneralLinearGroup.map (algebraMap L A) (C (n+1)))⁻¹ := by
  have hd : diagonalUnit L I (fun _ => (1:Lˣ))=1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  have hp : permutationUnit L (1:Equiv.Perm I)=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits)
  have hr : (C (n+1))⁻¹ * Y *
      MatrixSemilinearBaseChangeR8.frobenius I L (iterateFrobeniusEquiv L p k).toRingHom b 1 (C n) =
        diagonalUnit L I (fun _ => (1:Lˣ)) * permutationUnit L v := by
    change (C (n+1))⁻¹ * Y * (permutationUnit L 1 *
      MatrixSemilinearBaseChangeR8.word I L (iterateFrobeniusEquiv L p k).toRingHom b (C n) * (permutationUnit L 1)⁻¹) = _
    simp only [hp,inv_one,one_mul,mul_one,hd]
    exact chartFrame_residual I L w v hv b f R C0 Y hC0 n
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A
      (algebraMap L A x)=algebraMap L A (f x) :=
    (map_pow (algebraMap L A) x (p^k)).symm
  have h := base_chart I L (iterateFrobeniusEquiv L p k).toRingHom b 1 v Y (C n) (C (n+1))
    (fun _ => (1:Lˣ)) hr A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) hf t
  simpa only [TypeATorusForwardConjugationR8.matrixWord,mul_one] using h

end Feit.TypeARecursiveLeviChartsR9

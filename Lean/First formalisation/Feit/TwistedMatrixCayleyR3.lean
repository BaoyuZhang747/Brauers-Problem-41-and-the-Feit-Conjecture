import Feit.MatrixGraphFrobeniusR3
import Feit.MatrixFrobeniusCayleyR2
import Feit.CayleyConjugationR2

/-! Actual Cayley covariance for inverse-transpose Frobenius twisted by
an invertible Gram matrix. The coefficient automorphism is arbitrary;
only its square on the chosen trace-one scalar is constrained. -/

noncomputable section
namespace Feit.TwistedMatrixCayleyR3
open AllCharacteristicCayleyR2

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (σ : K ≃+* K) (H : (Matrix I I K)ˣ)

def lieFrobenius (x : Matrix I I K) : Matrix I I K :=
  (H⁻¹).val * MatrixFrobeniusCayleyR2.lieFrobenius σ.toRingHom x * H.val

theorem inverseTranspose_coefficients_val (u : (Matrix I I K)ˣ) :
    (MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients σ u)).val =
      MatrixFrobeniusCayleyR2.groupFrobenius σ.toRingHom u.val := by
  symm
  change Ring.inverse
      ((MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients σ u))⁻¹).val = _
  rw [Ring.inverse_unit, inv_inv]

theorem twisted_val (u : (Matrix I I K)ˣ) :
    (MatrixGraphFrobeniusR3.twisted σ H u).val =
      (H⁻¹).val * MatrixFrobeniusCayleyR2.groupFrobenius σ.toRingHom u.val * H.val := by
  rw [MatrixGraphFrobeniusR3.twisted_apply, Units.val_mul, Units.val_mul,
    inverseTranspose_coefficients_val]

theorem lieFrobenius_nilpotent (x : Matrix I I K) (hx : IsNilpotent x) :
    IsNilpotent (lieFrobenius σ H x) := by
  have h := (MatrixFrobeniusCayleyR2.lieFrobenius_nilpotent σ.toRingHom x hx).map
    (MulSemiringAction.toAlgEquiv K (Matrix I I K) (ConjAct.toConjAct H⁻¹)).toAlgHom
  exact h

theorem twisted_unipotent (u : (Matrix I I K)ˣ) (hu : IsNilpotent (u.val - 1)) :
    IsNilpotent ((MatrixGraphFrobeniusR3.twisted σ H u).val - 1) := by
  have h := (MatrixFrobeniusCayleyR2.groupFrobenius_unipotent σ.toRingHom u.val hu).map
    (MulSemiringAction.toAlgEquiv K (Matrix I I K) (ConjAct.toConjAct H⁻¹)).toAlgHom
  rw [map_sub, map_one] at h
  rw [twisted_val]
  exact h

variable (δ : K) (hsum : δ + σ δ = 1) (hdelta : σ (σ δ) = δ)

include hsum hdelta in
/-- The literal square on all actual unipotent matrix units. -/
theorem cayley_twisted (u : (Matrix I I K)ˣ) (hu : IsNilpotent (u.val - 1)) :
    cayley δ (σ δ) (MatrixGraphFrobeniusR3.twisted σ H u).val =
      lieFrobenius σ H (cayley δ (σ δ) u.val) := by
  rw [twisted_val]
  have h := cayley_conjugate H⁻¹ δ (σ δ) hsum
    (MatrixFrobeniusCayleyR2.groupFrobenius σ.toRingHom u.val)
    (MatrixFrobeniusCayleyR2.groupFrobenius_unipotent σ.toRingHom u.val hu)
  simp only [inv_inv] at h
  have hf : cayley δ (σ δ) (MatrixFrobeniusCayleyR2.groupFrobenius σ.toRingHom u.val) =
      MatrixFrobeniusCayleyR2.lieFrobenius σ.toRingHom (cayley δ (σ δ) u.val) :=
    MatrixFrobeniusCayleyR2.cayley_frobenius σ.toRingHom δ hsum hdelta u.val hu
  rw [h, hf]
  rfl

include hsum hdelta in
/-- The reverse square uses the same actual inverse Cayley unit. -/
theorem uncayley_twisted (x : Matrix I I K) (hx : IsNilpotent x) :
    (MatrixGraphFrobeniusR3.twisted σ H (uncayleyUnit δ (σ δ) x hx)).val =
      uncayley δ (σ δ) (lieFrobenius σ H x) := by
  have hf : MatrixFrobeniusCayleyR2.groupFrobenius σ.toRingHom (uncayley δ (σ δ) x) =
      uncayley δ (σ δ) (MatrixFrobeniusCayleyR2.lieFrobenius σ.toRingHom x) :=
    MatrixFrobeniusCayleyR2.uncayley_frobenius σ.toRingHom δ hsum hdelta x hx
  rw [twisted_val, uncayleyUnit_val, hf]
  have h := uncayley_conjugate H⁻¹ δ (σ δ)
    (MatrixFrobeniusCayleyR2.lieFrobenius σ.toRingHom x)
    (MatrixFrobeniusCayleyR2.lieFrobenius_nilpotent σ.toRingHom x hx)
  simpa only [inv_inv, lieFrobenius] using h.symm

end Feit.TwistedMatrixCayleyR3

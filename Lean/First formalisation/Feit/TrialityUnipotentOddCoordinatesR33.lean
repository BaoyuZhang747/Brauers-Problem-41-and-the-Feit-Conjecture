import Feit.TrialityUnipotentMatricesR33
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The literal odd-characteristic centralizer torus used in the manuscript.
The parameter z=a+i*b is inverted into actual matrix entries. Fixed-field
descent and the actual finite-torus norm remain separate applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentOddCoordinatesR33
open Matrix TrialityUnipotentMatricesR33
open scoped MatrixGroups

variable {L : Type*} [Field L]

def realPart (z : Lˣ) : L := ((z : L) + (z : L)⁻¹) / 2

def imagPart (i : L) (z : Lˣ) : L := ((z : L)⁻¹ - (z : L)) * i / 2

theorem coordinates_norm (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) (z : Lˣ) :
    realPart z ^ 2 + imagPart i z ^ 2 = 1 := by
  dsimp [realPart, imagPart]
  field_simp [h2, Units.ne_zero z]
  ring_nf
  simp only [hi]
  ring

theorem realPart_mul (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) (z w : Lˣ) :
    realPart (z * w) = realPart z * realPart w - imagPart i z * imagPart i w := by
  simp only [realPart, imagPart, Units.val_mul, _root_.mul_inv_rev]
  field_simp [h2, Units.ne_zero z, Units.ne_zero w]
  ring_nf
  simp only [hi]
  ring

theorem imagPart_mul (i : L) (h2 : (2 : L) ≠ 0) (z w : Lˣ) :
    imagPart i (z * w) = realPart z * imagPart i w + imagPart i z * realPart w := by
  simp only [realPart, imagPart, Units.val_mul, _root_.mul_inv_rev]
  field_simp [h2, Units.ne_zero z, Units.ne_zero w]
  ring

/-- diag(C_R(a,b),1), where the scalar parameter is z=a+i*b. -/
def rotation (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) (z : Lˣ) : SL(3, L) :=
  ⟨!![realPart z, -imagPart i z, 0; imagPart i z, realPart z, 0; 0, 0, 1], by
    simpa [Matrix.det_fin_three, pow_two] using coordinates_norm i hi h2 z⟩

def rotationHom (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) : Lˣ →* SL(3, L) where
  toFun := rotation i hi h2
  map_one' := by
    apply Subtype.ext
    change (!![realPart (1 : Lˣ), -imagPart i 1, 0;
      imagPart i 1, realPart 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) L) = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [realPart, imagPart] <;> field_simp [h2] <;> ring
  map_mul' z w := by
    apply Subtype.ext
    change (!![realPart (z*w), -imagPart i (z*w), 0;
      imagPart i (z*w), realPart (z*w), 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) L) =
      !![realPart z, -imagPart i z, 0; imagPart i z, realPart z, 0; 0, 0, 1] *
      !![realPart w, -imagPart i w, 0; imagPart i w, realPart w, 0; 0, 0, 1]
    rw [realPart_mul i hi h2, imagPart_mul i h2]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_fin_three] <;> ring

theorem rotation_commutes (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) (z : Lˣ) :
    Commute (rotation i hi h2 z) (oddMatrix : SL(3, L)) := by
  change rotation i hi h2 z * oddMatrix = oddMatrix * rotation i hi h2 z
  apply Subtype.ext
  change (!![realPart z, -imagPart i z, 0; imagPart i z, realPart z, 0; 0, 0, 1] :
    Matrix (Fin 3) (Fin 3) L) * !![0, -1, 0; 1, 0, 0; 0, 0, 1] =
    !![0, -1, 0; 1, 0, 0; 0, 0, 1] *
      !![realPart z, -imagPart i z, 0; imagPart i z, realPart z, 0; 0, 0, 1]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_fin_three]

theorem rotation_neg_one (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) :
    rotation i hi h2 (-1) = (oddMatrix : SL(3, L)) ^ 2 := by
  rw [pow_two]
  apply Subtype.ext
  change (!![realPart (-1 : Lˣ), -imagPart i (-1), 0;
    imagPart i (-1), realPart (-1), 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) L) =
    !![0, -1, 0; 1, 0, 0; 0, 0, 1] * !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  have ha : realPart (-1 : Lˣ) = -1 := by
    change ((-1 : L) + (-1)⁻¹) / 2 = -1
    rw [inv_neg, inv_one]
    apply (div_eq_iff h2).mpr
    ring
  have hb : imagPart i (-1 : Lˣ) = 0 := by simp [imagPart]
  rw [ha, hb]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_fin_three]

theorem rotation_map_fixed (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (sigma : L ≃+* L) (hsi : sigma i = i) (z : Lˣ) :
    SpecialLinearGroup.map sigma.toRingHom (rotation i hi h2 z) =
      rotation i hi h2 (Units.map sigma.toMonoidHom z) := by
  have hs2 : sigma (2 : L) = 2 := map_ofNat sigma 2
  apply Subtype.ext
  change (!![realPart z, -imagPart i z, 0; imagPart i z, realPart z, 0; 0, 0, 1] :
    Matrix (Fin 3) (Fin 3) L).map sigma =
    !![realPart (Units.map sigma.toMonoidHom z), -imagPart i (Units.map sigma.toMonoidHom z), 0;
      imagPart i (Units.map sigma.toMonoidHom z), realPart (Units.map sigma.toMonoidHom z), 0;
      0, 0, 1]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [realPart, imagPart, hsi, hs2]

theorem rotation_map_negated (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (sigma : L ≃+* L) (hsi : sigma i = -i) (z : Lˣ) :
    SpecialLinearGroup.map sigma.toRingHom (rotation i hi h2 z) =
      rotation i hi h2 ((Units.map sigma.toMonoidHom z)⁻¹) := by
  have hs2 : sigma (2 : L) = 2 := map_ofNat sigma 2
  apply Subtype.ext
  change (!![realPart z, -imagPart i z, 0; imagPart i z, realPart z, 0; 0, 0, 1] :
    Matrix (Fin 3) (Fin 3) L).map sigma =
    !![realPart ((Units.map sigma.toMonoidHom z)⁻¹),
      -imagPart i ((Units.map sigma.toMonoidHom z)⁻¹), 0;
      imagPart i ((Units.map sigma.toMonoidHom z)⁻¹),
      realPart ((Units.map sigma.toMonoidHom z)⁻¹), 0; 0, 0, 1]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [realPart, imagPart, hsi, hs2] <;> ring

end Feit.TrialityUnipotentOddCoordinatesR33

import Feit.TrialityUnipotentOddFrobeniusR33

/-! The actual two-dimensional rotation needed on the first symplectic plane.
Scalar identities and norm surjectivity are reused; no SL3 subgroup of the
original symplectic group is assumed, including in rank two. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticRotation2R34
open Matrix TrialityUnipotentOddCoordinatesR33
open FieldPrimeCyclicTwelveMatricesR32 FiniteFieldFixedMatricesR3
open scoped MatrixGroups

variable {L : Type*} [Field L]

def rotation2 (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (z : Lˣ) : SL(2, L) :=
  ⟨!![realPart z, -imagPart i z; imagPart i z, realPart z], by
    simpa [Matrix.det_fin_two_of, pow_two] using coordinates_norm i hi h2 z⟩

def rotation2Hom (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) :
    Lˣ →* SL(2, L) where
  toFun := rotation2 i hi h2
  map_one' := by
    apply Subtype.ext
    change (!![realPart (1 : Lˣ), -imagPart i 1;
      imagPart i 1, realPart 1] : Matrix (Fin 2) (Fin 2) L) = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [TrialityUnipotentOddCoordinatesR33.realPart, imagPart] <;>
      field_simp [h2] <;> ring
  map_mul' z w := by
    apply Subtype.ext
    change (!![realPart (z*w), -imagPart i (z*w);
      imagPart i (z*w), realPart (z*w)] : Matrix (Fin 2) (Fin 2) L) =
      !![realPart z, -imagPart i z; imagPart i z, realPart z] *
        !![realPart w, -imagPart i w; imagPart i w, realPart w]
    rw [realPart_mul i hi h2, imagPart_mul i h2]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_fin_two] <;> ring

theorem rotation2_commutes_quarter (i : L) (hi : i ^ 2 = -1)
    (h2 : (2 : L) ≠ 0) (z : Lˣ) :
    Commute (rotation2 i hi h2 z) (quarter : SL(2, L)) := by
  change rotation2 i hi h2 z * quarter = quarter * rotation2 i hi h2 z
  apply Subtype.ext
  change (rotation2 i hi h2 z : Matrix (Fin 2) (Fin 2) L) *
      (quarter : SL(2, L)) = (quarter : SL(2, L)) *
      (rotation2 i hi h2 z : Matrix (Fin 2) (Fin 2) L)
  rw [SL2BruhatCoordinatesR19.weyl_inv_coe]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [rotation2, Matrix.mul_fin_two]

theorem rotation2_neg_one (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) :
    rotation2 i hi h2 (-1) = (quarter : SL(2, L)) ^ 2 := by
  apply Subtype.ext
  rw [quarter_square]
  have ha : realPart (-1 : Lˣ) = -1 := by
    change ((-1 : L) + (-1)⁻¹) / 2 = -1
    rw [inv_neg, inv_one]
    apply (div_eq_iff h2).mpr
    ring
  have hb : imagPart i (-1 : Lˣ) = 0 := by simp [imagPart]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [rotation2, ha, hb]

/-- Project the already proved scalar covariance to the actual two by two block. -/
theorem rotation2_covariance (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (tau : MulAut Lˣ) (sigma : L ≃+* L)
    (hc : ∀ z : Lˣ, rotation i hi h2 (tau z) =
      SpecialLinearGroup.map sigma.toRingHom (rotation i hi h2 z)) (z : Lˣ) :
    rotation2 i hi h2 (tau z) =
      SpecialLinearGroup.map sigma.toRingHom (rotation2 i hi h2 z) := by
  apply Subtype.ext
  ext a b
  have h := congrArg (fun M : SL(3, L) => M a.castSucc b.castSucc) (hc z)
  change rotation i hi h2 (tau z) a.castSucc b.castSucc =
    sigma (rotation i hi h2 z a.castSucc b.castSucc) at h
  change rotation2 i hi h2 (tau z) a b = sigma (rotation2 i hi h2 z a b)
  fin_cases a <;> fin_cases b <;> simpa [rotation2, rotation] using h

end Feit.OddSymplecticRotation2R34

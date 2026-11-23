import Feit.MatchedRepresentationUnits
import Feit.CommonLiftKernel

/-!
# Normalized centralizer values of the constructed tensor pair

This proves the final trace calculation of round08 `red:compositum` for the
actual associated projective matrices and their inverse-factor tensor
representations. The lift of a centralizing element lies in the action kernel;
the two matrices consequently have the same scalar. Their different normal
degrees cancel in the normalized character values.

The Clifford parametrisation, irreducibility and field-compositum conclusions
are not asserted here. The multiplicity dimension is unrestricted.
-/

noncomputable section
namespace Feit.AssociatedProjective

open Feit.CommonLift Feit.ProjectiveCochains Feit.ProjectiveTensor
open scoped Kronecker

variable {V Ω K ι κ μ : Type*} [Group V] [Group Ω] [Field K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- A centralizing ambient element lifts into the actual target-action kernel. -/
def centralizerLift (D : Data N U H) (d : Subgroup.centralizer (N : Set V)) :
    D.actionOmega.ker :=
  ⟨D.lift (d : V), by
    change D.actionOmega (D.lift (d : V)) = 1
    rw [D.lift_action]
    exact D.actionV_kernel.symm.le d.property⟩

omit [Nonempty ι] in
theorem upper_projective_scalar (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (d : Subgroup.centralizer (N : Set V)) :
    (R.projective D (d : V) : Matrix ι ι K) =
      (R.scalarCharacter (centralizerLift D d) : K) • 1 :=
  R.scalar (centralizerLift D d)

omit [Nonempty ι] in
theorem lower_projective_scalar (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (S : LowerScalarRepresentation (κ := κ) D R)
    (u : U) (hu : (u : V) ∈ Subgroup.centralizer (N : Set V)) :
    (S.projective D R u : Matrix κ κ K) =
      (R.scalarCharacter (centralizerLift D ⟨(u : V), hu⟩) : K) • 1 :=
  S.scalar (lowerLift D u) (centralizerLift D ⟨(u : V), hu⟩).property

/-- The actual upper tensor representation, with inverse factor inflated from
the genuine quotient. -/
def upperTensor (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K))) : Representation K V ((ι × μ) → K) :=
  tensorRepresentationOfUnits
    (fun v w => R.factor D (QuotientGroup.mk' N v) (QuotientGroup.mk' N w))
    (R.projective D) (fun v => B (QuotientGroup.mk' N v))
    (R.hasMatrixFactor D) (matrixFactor_comap (QuotientGroup.mk' N) _ _ hB)

/-- The actual lower tensor representation, using the same multiplicity
matrices and the same quotient factor. -/
def lowerTensor (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (S : LowerScalarRepresentation (κ := κ) D R)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K))) : Representation K U ((κ × μ) → K) :=
  tensorRepresentationOfUnits
    (fun u v : U => R.factor D (QuotientGroup.mk' N (u : V))
      (QuotientGroup.mk' N (v : V)))
    (S.projective D R) (fun u : U => B (QuotientGroup.mk' N (u : V)))
    (S.hasMatrixFactor D R) (by
      intro u v
      simpa only [Subgroup.coe_mul, map_mul] using
        hB (QuotientGroup.mk' N (u : V)) (QuotientGroup.mk' N (v : V)))

theorem upperTensor_character_centralizer (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K)))
    (d : Subgroup.centralizer (N : Set V)) :
    (upperTensor D R B hB).character (d : V) =
      (Fintype.card ι : K) * ((R.scalarCharacter (centralizerLift D d) : K) *
        Matrix.trace (B (QuotientGroup.mk' N (d : V)) : Matrix μ μ K)) := by
  rw [upperTensor, tensorRepresentationOfUnits_character, upper_projective_scalar]
  simp [mul_comm, mul_left_comm]

theorem lowerTensor_character_centralizer (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (S : LowerScalarRepresentation (κ := κ) D R)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K)))
    (u : U) (hu : (u : V) ∈ Subgroup.centralizer (N : Set V)) :
    (lowerTensor D R S B hB).character u =
      (Fintype.card κ : K) * ((R.scalarCharacter (centralizerLift D ⟨(u : V), hu⟩) : K) *
        Matrix.trace (B (QuotientGroup.mk' N (u : V)) : Matrix μ μ K)) := by
  change LinearMap.trace K _ (Matrix.toLin'
    ((S.projective D R u : Matrix κ κ K) ⊗ₖ
      (B (QuotientGroup.mk' N (u : V)) : Matrix μ μ K))) = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_kronecker,
    lower_projective_scalar D R S u hu]
  simp [mul_comm, mul_left_comm]

theorem upperTensor_character_one (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K))) :
    (upperTensor D R B hB).character 1 = (Fintype.card ι : K) * (Fintype.card μ : K) := by
  simp

theorem lowerTensor_character_one (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D)
    (S : LowerScalarRepresentation (κ := κ) D R)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K))) :
    (lowerTensor D R S B hB).character 1 = (Fintype.card κ : K) * (Fintype.card μ : K) := by
  simp

/-- Normalized centralizer restrictions agree for the constructed ordinary
tensor pair. Nonzero normal degrees are explicit; no irreducibility or fixed
multiplicity degree is assumed. -/
theorem normalized_tensor_characters_equal [CharZero K] [Nonempty κ]
    (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)
    (S : LowerScalarRepresentation (κ := κ) D R)
    (B : V ⧸ N → (Matrix μ μ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (R.factor D q r)⁻¹)
      (fun q => (B q : Matrix μ μ K)))
    (u : U) (hu : (u : V) ∈ Subgroup.centralizer (N : Set V)) :
    (upperTensor D R B hB).character (u : V) / (upperTensor D R B hB).character 1 =
      (lowerTensor D R S B hB).character u / (lowerTensor D R S B hB).character 1 := by
  rw [upperTensor_character_centralizer D R B hB ⟨(u : V), hu⟩,
    lowerTensor_character_centralizer D R S B hB u hu,
    upperTensor_character_one, lowerTensor_character_one]
  exact normalized_common_scalar_eq _ _ _ _ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Feit.AssociatedProjective

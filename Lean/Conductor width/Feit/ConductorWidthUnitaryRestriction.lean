import Feit.ConductorWidthUnitaryGroup
import Feit.StandardUnitaryDeterminantQuotientR3
import Feit.CentralProductRestriction
import Feit.CharacterTransport

/-!
At the parameters of conductor-width Lemma 3.1, the actual GU3 is
the product of SU3 and its scalar subgroup. Consequently a genuine
irreducible GU3 character restricts irreducibly to SU3, with unchanged
degree and no enlarged field. This does not assume or construct the
specific Weil character required by the manuscript.
-/

noncomputable section
namespace Feit.ConductorWidthUnitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

variable (q : ℕ) [Fact q.Prime]

abbrev GU3 := standardGU (ZMod q) (QuadraticField q) (quadratic_degree q) 3

abbrev normOne := normOneUnits (ZMod q) (QuadraticField q) (quadratic_degree q)

abbrev scalar (z : normOne q) : GU3 q :=
  ScalarPrimaryIndicesR6.standardScalar (ZMod q) (QuadraticField q) (quadratic_degree q) 3 z

abbrev determinant : GU3 q →* normOne q :=
  determinantHom (ZMod q) (QuadraticField q) (quadratic_degree q) 3

abbrev specialInclusion : SU3 q →* GU3 q :=
  toGU (ZMod q) (QuadraticField q) (quadratic_degree q) 3

theorem scalar_central (z : normOne q) : scalar q z ∈ Subgroup.center (GU3 q) := by
  apply Subgroup.mem_center_iff.mpr
  intro B
  apply Subtype.ext
  apply Units.ext
  change B.val.val * Matrix.scalar (Fin 3) (z.val : QuadraticField q) =
    Matrix.scalar (Fin 3) (z.val : QuadraticField q) * B.val.val
  exact (Matrix.scalar_commute (n := Fin 3) (z.val : QuadraticField q)
    (Commute.all _) B.val.val).symm

theorem determinant_scalar (z : normOne q) : determinant q (scalar q z) = z ^ 3 := by
  apply Subtype.ext
  apply Units.ext
  change Matrix.det (Matrix.scalar (Fin 3) (z.val : QuadraticField q)) =
    (z.val : QuadraticField q) ^ 3
  simp only [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem normOne_card : Nat.card (normOne q) = q + 1 := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    FiniteFieldPowerIndexR3.normOneUnits_card (ZMod q) (QuadraticField q) (quadratic_degree q)

/-- The scalar cube map is genuinely surjective for both manuscript cases. -/
theorem normOne_cube_surjective (hq : Admissible q) :
    Function.Surjective (fun z : normOne q => z ^ 3) := by
  have hcop : (Nat.card (normOne q)).Coprime 3 := by
    rw [normOne_card]
    exact (admissible_coprime_three hq).symm
  exact hcop.pow_left_bijective.surjective

/-- Every original GU matrix factors through the original SU inclusion
and a scalar matrix; no abstract group identification is supplied. -/
theorem special_scalar_factor (hq : Admissible q) (g : GU3 q) :
    ∃ n : SU3 q, ∃ z : normOne q, g = specialInclusion q n * scalar q z := by
  obtain ⟨z, hz⟩ := normOne_cube_surjective q hq (determinant q g)
  change z ^ 3 = determinant q g at hz
  have hk : g * (scalar q z)⁻¹ ∈ (determinant q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, determinant_scalar, hz, mul_inv_cancel]
  rw [determinantHom_ker] at hk
  obtain ⟨n, hn⟩ := hk
  exact ⟨n, z, by rw [hn, inv_mul_cancel_right]⟩

private theorem special_center_factor (hq : Admissible q) (g : GU3 q) :
    ∃ n : (specialInclusion q).range, ∃ c : Subgroup.center (GU3 q),
      g = (n : GU3 q) * (c : GU3 q) := by
  obtain ⟨n, z, hz⟩ := special_scalar_factor q hq g
  exact ⟨⟨specialInclusion q n, ⟨n, rfl⟩⟩, ⟨scalar q z, scalar_central q z⟩, hz⟩

def specialImageEquiv : SU3 q ≃* (specialInclusion q).range :=
  MonoidHom.ofInjective (f := specialInclusion q) (by
    intro x y h
    exact Subtype.ext (congrArg (fun z : GU3 q => z.val) h))

/-- Literal restriction of a genuine GU3 irreducible character to SU3. -/
def restrictCharacter (hq : Admissible q) (χ : OrdinaryIrreducibleCharacter (GU3 q)) :
    OrdinaryIrreducibleCharacter (SU3 q) :=
  (CentralProductRestriction.character (specialInclusion q).range
    (Subgroup.center (GU3 q)) (special_center_factor q hq) le_rfl χ).pullback
      (specialImageEquiv q).toMonoidHom (specialImageEquiv q).surjective

@[simp] theorem restrictCharacter_apply (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter (GU3 q)) (g : SU3 q) :
    (restrictCharacter q hq χ).character g = χ.character (specialInclusion q g) := rfl

@[simp] theorem restrictCharacter_degree (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter (GU3 q)) :
    (restrictCharacter q hq χ).degree = χ.degree := rfl

theorem restrictCharacter_field_le (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter (GU3 q)) :
    (restrictCharacter q hq χ).field ≤ χ.field := by
  apply characterField_le_iff.mpr
  intro g
  exact mem_characterField χ.character (specialInclusion q g)

end Feit.ConductorWidthUnitary

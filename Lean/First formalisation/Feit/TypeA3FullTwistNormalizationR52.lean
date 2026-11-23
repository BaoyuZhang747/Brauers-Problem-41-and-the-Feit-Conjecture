import Feit.TypeA3FullTwistScalarR52
import Feit.E6TwistedAntiLabelsR52
import Feit.E6FullTwistNormalizationR43

/-! The original four-letter normalization on the same Hecke component.
The exponent is the literal previously computed cell-content exponent.
Only individual Murphy eigenvalues are input: the scalar square is derived. -/
noncomputable section
set_option Elab.async false
namespace Feit.TypeA3FullTwistNormalizationR52
open PartitionJordanStringsR3
open E6FullTwistNormalizationR43

theorem same_partitionExponent (mu : PartitionOf 4) :
    TypeA3FullTwistScalarR52.partitionExponent mu =
      E6TwistedAntiLabelsR52.partitionExponent mu := rfl

def halfExponent (mu : PartitionOf 4) : ℤ :=
  E6TwistedAntiLabelsR52.partitionExponent mu / 2

theorem halfExponent_double (mu : PartitionOf 4) :
    halfExponent mu * 2 = TypeA3FullTwistScalarR52.partitionExponent mu := by
  rw [same_partitionExponent]
  obtain ⟨k, hk⟩ := E6TwistedAntiLabelsR52.exponent_even mu
  dsimp [halfExponent]
  omega

theorem halfExponent_nonnegative (mu : PartitionOf 4) : 0 ≤ halfExponent mu := by
  have h := E6TwistedAntiLabelsR52.exponent_nonnegative mu
  dsimp [halfExponent]
  omega

variable {K : Type*} [Field K]

def normalizingScalar (mu : PartitionOf 4) (q : K) : K := q ^ halfExponent mu

theorem normalizingScalar_ne_zero (mu : PartitionOf 4) (q : K) (hq : q ≠ 0) :
    normalizingScalar mu q ≠ 0 := zpow_ne_zero _ hq

theorem normalizingScalar_square (mu : PartitionOf 4) (q : K) :
    normalizingScalar mu q ^ 2 = q ^ TypeA3FullTwistScalarR52.partitionExponent mu := by
  dsimp [normalizingScalar]
  rw [← zpow_natCast (q ^ halfExponent mu) 2, ← zpow_mul]
  change q ^ (halfExponent mu * 2) = _
  rw [halfExponent_double]

variable {A V Tab : Type*} [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V]

/-- The actual original unit is normalized in K, and keeps its same inner action. -/
theorem same_component_normalized_involution (mu : PartitionOf 4) (q : K) (hq : q ≠ 0)
    (b : Module.Basis Tab K V)
    (labels : Tab → (Fin 4 ≃ TypeA3FullTwistScalarR52.Cells mu))
    (H : CoxeterHeckePresentationR2.TypeA K 4 q →ₐ[K] A)
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (hseminormal : ∀ t k,
      (1 + (q - 1) • sigma (H (TypeA3FullTwistScalarR52.additive q k))) (b t) =
        q ^ TypeA3FullTwistScalarR52.cellContent mu (labels t k) • b t)
    (T : Aˣ) (hT : T.val = H (TypeA3FullTwistProductR52.delta q)) :
    normalizedUnit T (normalizingScalar mu q) (normalizingScalar_ne_zero mu q hq) ^ 2 = 1 ∧
      ∀ a : A,
        (normalizedUnit T (normalizingScalar mu q) (normalizingScalar_ne_zero mu q hq)).val *
            a * (normalizedUnit T (normalizingScalar mu q) (normalizingScalar_ne_zero mu q hq)).inv =
          T.val * a * T.inv := by
  constructor
  · apply normalized_square
    rw [normalizingScalar_square, hT]
    exact TypeA3FullTwistScalarR52.full_twist_component mu q hq b labels H sigma hsigma hseminormal
  · exact normalized_conjugation T (normalizingScalar mu q) (normalizingScalar_ne_zero mu q hq)

end Feit.TypeA3FullTwistNormalizationR52

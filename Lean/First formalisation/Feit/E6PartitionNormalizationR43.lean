import Feit.E6FullTwistNormalizationR43
import Feit.E6InvolutionPartitionExponentsR43

/-! Concrete coefficient normalization indexed by the actual partitions of six.
This uses the retained finite exponent calculation. It does not identify the
partition labels with Hecke constituents or prove the original full-twist
identity: the exact scalar square remains a displayed input. -/
noncomputable section
namespace Feit.E6PartitionNormalizationR43
open E6FullTwistNormalizationR43 E6InvolutionPartitionExponentsR43
open PartitionJordanStringsR3

def naturalExponent (mu : PartitionOf 6) : ℕ := (partitionExponent mu).toNat

theorem naturalExponent_cast (mu : PartitionOf 6) :
    (naturalExponent mu : ℤ) = partitionExponent mu :=
  Int.toNat_of_nonneg (exponent_nonnegative mu)

/-- Every other actual partition has an integral half-exponent. -/
theorem even_twice_half (mu : PartitionOf 6) (hmu : mu ≠ diagramEquiv 5) :
    2 * (naturalExponent mu / 2) = naturalExponent mu := by
  have hn := exponent_nonnegative mu
  have hc := naturalExponent_cast mu
  have hnot : partitionExponent mu % 2 ≠ 1 :=
    fun h => hmu ((odd_exponent_iff mu).mp h)
  have hlo := Int.emod_nonneg (partitionExponent mu) (by decide : (2 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos (partitionExponent mu) (by decide : (0 : ℤ) < 2)
  omega

theorem naturalExponent_special : naturalExponent (diagramEquiv 5) = 15 := by
  simp [naturalExponent, diagram_exponents, exponentTable]

theorem rational_partition_scalar (q : ℕ) (mu : PartitionOf 6)
    (hmu : mu ≠ diagramEquiv 5) :
    rationalScalar q (naturalExponent mu / 2) ^ 2 = (q : ℚ) ^ naturalExponent mu := by
  rw [rationalScalar_square, even_twice_half mu hmu]

/-- The rational correction for every nonspecial partition, under its exact
original full-twist equation. -/
theorem rational_partition_fullTwist {A : Type*} [Ring A] [Algebra ℚ A]
    (q : ℕ) (hq : 0 < q) (mu : PartitionOf 6) (hmu : mu ≠ diagramEquiv 5)
    (T : Aˣ) (hT : T.val ^ 2 = (q : ℚ) ^ naturalExponent mu • (1 : A)) :
    normalizedUnit T (rationalScalar q (naturalExponent mu / 2))
      (rationalScalar_ne_zero q (naturalExponent mu / 2) hq) ^ 2 = 1 :=
  normalized_fullTwist T (q : ℚ) _ (naturalExponent mu) _
    (rational_partition_scalar q mu hmu) hT

theorem quadratic_special_scalar (q : ℕ) :
    quadraticScalar q 7 ^ 2 = (q : quadraticField q) ^ naturalExponent (diagramEquiv 5) := by
  rw [quadraticScalar_square, naturalExponent_special]

/-- The (3,2,1) correction is literally q^7*sqrt(q) over Q(sqrt(q)). -/
theorem quadratic_special_fullTwist {A : Type*} [Ring A] (q : ℕ)
    [Algebra (quadraticField q) A] (hq : 0 < q)
    (T : Aˣ)
    (hT : T.val ^ 2 = (q : quadraticField q) ^ naturalExponent (diagramEquiv 5) • (1 : A)) :
    normalizedUnit T (quadraticScalar q 7) (quadraticScalar_ne_zero q 7 hq) ^ 2 = 1 :=
  normalized_fullTwist T (q : quadraticField q) _ (naturalExponent (diagramEquiv 5)) _
    (quadratic_special_scalar q) hT

end Feit.E6PartitionNormalizationR43

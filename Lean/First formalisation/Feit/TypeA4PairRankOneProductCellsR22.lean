import Feit.TypeA4PairRankOneGaussR22

/-! Exhaustive multiplication of one original positive and opposite root
parameter over a field. The singular denominator gives the literal Weyl
cell; no normal form for the whole generated subgroup is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneProductCellsR22
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairCorootTorusR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRankOneGaussR22

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem singular_parameter_ne_zero (s t : k) (hu : 1 + s * t = 0) : s ≠ 0 := by
  intro hs
  have hz : (1 : k) = 0 := by simpa only [hs, zero_mul, add_zero] using hu
  exact one_ne_zero hz

theorem singular (i : Fin 8) (s t : k) (hu : 1 + s * t = 0) :
    rootHom k i (Multiplicative.ofAdd s) * oppositeRootHom k i (Multiplicative.ofAdd t) =
      rankOneUnit k i (Units.mk0 s (singular_parameter_ne_zero k s t hu)) *
        rootHom k i (Multiplicative.ofAdd (-s)) := by
  have hs := singular_parameter_ne_zero k s t hu
  have hst : s * t = -1 := eq_neg_of_add_eq_zero_right hu
  have ht : t = -s⁻¹ := by
    calc
      t = s⁻¹ * (s * t) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      _ = -s⁻¹ := by rw [hst, mul_neg_one]
  calc
    rootHom k i (Multiplicative.ofAdd s) * oppositeRootHom k i (Multiplicative.ofAdd t) =
        rootHom k i (Multiplicative.ofAdd s) *
          oppositeRootHom k i (Multiplicative.ofAdd (-s⁻¹)) := by rw [ht]
    _ = _ := by simp [rankOneUnit, ofAdd_neg, mul_assoc]

theorem root_product_cases (i : Fin 8) (s t : k) :
    rootHom k i (Multiplicative.ofAdd s) * oppositeRootHom k i (Multiplicative.ofAdd t) =
      if hu : 1 + s * t = 0 then
        rankOneUnit k i (Units.mk0 s (singular_parameter_ne_zero k s t hu)) *
          rootHom k i (Multiplicative.ofAdd (-s))
      else
        oppositeRootHom k i (Multiplicative.ofAdd (t / (1 + s * t))) *
          corootUnit k (basisRoot i) (Units.mk0 (1 + s * t) hu) *
            rootHom k i (Multiplicative.ofAdd (s / (1 + s * t))) := by
  split_ifs with hu
  · exact singular k i s t hu
  · exact gauss k i s t hu

end Feit.TypeA4PairRankOneProductCellsR22

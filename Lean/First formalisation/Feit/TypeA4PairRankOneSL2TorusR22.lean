import Feit.TypeA4PairRankOneSL2MapR22

/-! The actual SL2 map matches the original coroot units and the
inverse-oriented Weyl matrix used by the historical SL2 coordinates. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneSL2TorusR22
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairCorootTorusR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRankOneSL2MapR22
open SL2BruhatCoordinatesR19

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem sl2Hom_weyl (i : Fin 8) :
    sl2Hom k i weyl = (simpleUnit k i)⁻¹ := by
  rw [weyl_word]
  simp only [map_mul, sl2Hom_upper, sl2Hom_lower]
  simpa [rankOneUnit] using rankOneUnit_negOne k i

theorem sl2Hom_weyl_inv (i : Fin 8) :
    sl2Hom k i weyl⁻¹ = simpleUnit k i := by
  rw [map_inv, sl2Hom_weyl, inv_inv]

theorem sl2Hom_diagonal (i : Fin 8) (a : k) (ha : a ≠ 0) :
    sl2Hom k i (diagonal a ha) = corootUnit k (basisRoot i) (Units.mk0 a ha) := by
  rw [diagonal_word]
  simp only [map_mul, sl2Hom_upper, sl2Hom_lower, sl2Hom_weyl]
  change rankOneUnit k i (Units.mk0 a ha) * (simpleUnit k i)⁻¹ = _
  rw [← rankOneUnit_negOne]
  exact rankOneUnit_factorization k i (Units.mk0 a ha)

theorem sl2Hom_diagonal_unit (i : Fin 8) (a : kˣ) :
    sl2Hom k i (diagonal a.val a.ne_zero) = corootUnit k (basisRoot i) a := by
  simpa only [Units.mk0_val] using sl2Hom_diagonal k i a.val a.ne_zero

end Feit.TypeA4PairRankOneSL2TorusR22

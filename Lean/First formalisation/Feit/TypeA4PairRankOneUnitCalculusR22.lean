import Feit.TypeA4PairRankOneConjugationR21

/-! Unit-parameter rank-one identities on the original matrix carrier.
The two triangular decompositions and the coroot ratio follow from the
actual additive root maps and the proved Weyl conjugation. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneUnitCalculusR22
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21
open TypeA4PairCorootTorusR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRankOneConjugationR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem rankOneUnit_neg (i : Fin 8) (a : kˣ) :
    rankOneUnit k i (-a) = (rankOneUnit k i a)⁻¹ := by
  simp [rankOneUnit, mul_inv_rev, ofAdd_neg, mul_assoc]

theorem rankOneUnit_eq_coroot_mul (i : Fin 8) (a : kˣ) :
    rankOneUnit k i a = corootUnit k (basisRoot i) a * simpleUnit k i := by
  have h := rankOneUnit_factorization k i a
  rw [rankOneUnit_negOne] at h
  calc
    rankOneUnit k i a =
        (rankOneUnit k i a * (simpleUnit k i)⁻¹) * simpleUnit k i := by simp
    _ = corootUnit k (basisRoot i) a * simpleUnit k i := by rw [h]

theorem rankOneUnit_ratio (i : Fin 8) (a b : kˣ) :
    rankOneUnit k i a * (rankOneUnit k i b)⁻¹ =
      corootUnit k (basisRoot i) (a * b⁻¹) := by
  have h : corootUnit k (basisRoot i) (a * b⁻¹) * rankOneUnit k i b =
      rankOneUnit k i a := by
    rw [rankOneUnit_eq_coroot_mul k i b, ← mul_assoc, ← corootUnit_mul]
    simp only [inv_mul_cancel_right]
    exact (rankOneUnit_eq_coroot_mul k i a).symm
  rw [← h, mul_inv_cancel_right]

theorem rootHom_unit_decomposition (i : Fin 8) (a : kˣ) :
    rootHom k i (Multiplicative.ofAdd a.val) =
      oppositeRootHom k i (Multiplicative.ofAdd (a⁻¹).val) *
        rankOneUnit k i a * oppositeRootHom k i (Multiplicative.ofAdd (a⁻¹).val) := by
  have hs : -((a⁻¹).val ^ 2 * (-a.val)) = (a⁻¹).val := by
    calc
      -((a⁻¹).val ^ 2 * (-a.val)) =
          (a⁻¹).val * ((a⁻¹).val * a.val) := by ring
      _ = (a⁻¹).val := by rw [Units.inv_mul, mul_one]
  have hc := rankOneUnit_rootHom_conjugation k i a (-a.val)
  rw [hs] at hc
  have hm : rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd (-a.val)) =
      oppositeRootHom k i (Multiplicative.ofAdd (a⁻¹).val) * rankOneUnit k i a := by
    calc
      rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd (-a.val)) =
          (rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd (-a.val)) *
            (rankOneUnit k i a)⁻¹) * rankOneUnit k i a := by simp
      _ = _ := by rw [hc]
  have he : rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd (-a.val)) =
      rootHom k i (Multiplicative.ofAdd a.val) *
        oppositeRootHom k i (Multiplicative.ofAdd (-(a⁻¹).val)) := by
    simp [rankOneUnit, ofAdd_neg, mul_assoc]
  calc
    rootHom k i (Multiplicative.ofAdd a.val) =
        (rootHom k i (Multiplicative.ofAdd a.val) *
          oppositeRootHom k i (Multiplicative.ofAdd (-(a⁻¹).val))) *
            oppositeRootHom k i (Multiplicative.ofAdd (a⁻¹).val) := by
      simp [ofAdd_neg, mul_assoc]
    _ = _ := by rw [← he, hm]

theorem oppositeRootHom_unit_decomposition (i : Fin 8) (a : kˣ) :
    oppositeRootHom k i (Multiplicative.ofAdd (a⁻¹).val) =
      rootHom k i (Multiplicative.ofAdd a.val) * (rankOneUnit k i a)⁻¹ *
        rootHom k i (Multiplicative.ofAdd a.val) := by
  simp [rankOneUnit, mul_inv_rev, ofAdd_neg, mul_assoc]

theorem oppositeRootHom_rankOneUnit (i : Fin 8) (a : kˣ) (t : k) :
    oppositeRootHom k i (Multiplicative.ofAdd t) * rankOneUnit k i a =
      rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd (-(a.val ^ 2 * t))) := by
  have hs : -((a⁻¹).val ^ 2 * (-(a.val ^ 2 * t))) = t := by
    calc
      -((a⁻¹).val ^ 2 * (-(a.val ^ 2 * t))) =
          ((a⁻¹).val * a.val) * ((a⁻¹).val * a.val) * t := by ring
      _ = t := by simp only [Units.inv_mul, one_mul]
  have hc := rankOneUnit_rootHom_conjugation k i a (-(a.val ^ 2 * t))
  rw [hs] at hc
  calc
    oppositeRootHom k i (Multiplicative.ofAdd t) * rankOneUnit k i a =
        (rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd (-(a.val ^ 2 * t))) *
          (rankOneUnit k i a)⁻¹) * rankOneUnit k i a := by rw [hc]
    _ = _ := by simp

theorem oppositeRootHom_rankOneUnit_inv (i : Fin 8) (a : kˣ) (t : k) :
    oppositeRootHom k i (Multiplicative.ofAdd t) * (rankOneUnit k i a)⁻¹ =
      (rankOneUnit k i a)⁻¹ *
        rootHom k i (Multiplicative.ofAdd (-(a.val ^ 2 * t))) := by
  simpa only [rankOneUnit_neg, Units.val_neg, neg_sq] using
    oppositeRootHom_rankOneUnit k i (-a) t

end Feit.TypeA4PairRankOneUnitCalculusR22

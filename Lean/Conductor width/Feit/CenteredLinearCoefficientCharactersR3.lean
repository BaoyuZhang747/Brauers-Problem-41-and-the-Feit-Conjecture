import Feit.LinearCoefficientAutomorphismsR3
import Feit.CenteredDatumFrobeniusR3
import Feit.CenteredUnipotentHeisenbergR2
import Feit.TraceAdditiveCharacterTransportR2
import Feit.FiniteHeisenbergDomainTransportR2

/-! Actual coefficient automorphisms of SL and U1/U2 preserve the original
centered theta and eta. Invariance is derived from the literal zero-one D
and the trace to the prime field; the final automorphism is actual p-power
Frobenius, not a supplied abstract automorphism with desired properties. -/

noncomputable section
namespace Feit.CenteredLinearCoefficientCharactersR3
open CenteredJordanSumR2 CenteredUnipotentHeisenbergR2 LinearCoefficientAutomorphismsR3
open WeightedUnipotentSubgroupsR2 WeightedUnipotentThetaInvarianceR2

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (σ : K ≃ₐ[ZMod p] K)

theorem mem_normal_iff (u : upper K lengths) :
    filtration σ.toRingEquiv (weights lengths) 1 zero_lt_one u ∈ normal K lengths ↔
      u ∈ normal K lengths :=
  coefficients_mem_iff σ.toRingEquiv (weights lengths) 2 (by decide) u.val

def normalAutomorphism : MulAut (normal K lengths) :=
  FiniteHeisenbergDomainTransportR2.restriction (normal K lengths)
    (filtration σ.toRingEquiv (weights lengths) 1 zero_lt_one)
    (mem_normal_iff p K lengths σ)

theorem trace_covariance (u : WeightedUnipotentTraceCharacterR2.second (K := K) (weights lengths)) :
    Matrix.trace (shiftOperator lengths K *
      ((filtration σ.toRingEquiv (weights lengths) 2 (by decide) u).val.val - 1)) =
        σ (Matrix.trace (shiftOperator lengths K * (u.val.val - 1))) := by
  have h := TraceAdditiveCharacterTransportR2.matrixPairing_coefficients p K σ
    (shiftOperator lengths K) (u.val.val - 1)
  have hD := CenteredDatumFrobeniusR3.coefficients_shiftOperator σ.toRingEquiv lengths
  change (shiftOperator lengths K).map σ = _ at hD
  change Matrix.trace ((shiftOperator lengths K).map σ * (u.val.val - 1).map σ) = _ at h
  rw [hD] at h
  change Matrix.trace (shiftOperator lengths K * (u.val.val.map σ - 1)) = _
  simpa only [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ),
    TraceAdditiveCharacterTransportR2.matrixPairing] using h

theorem theta_invariant (u : WeightedUnipotentTraceCharacterR2.second (K := K) (weights lengths)) :
    WeightedUnipotentTraceCharacterR2.theta p (weights lengths) (shiftOperator lengths K)
      (shiftOperator_mem_grade lengths K)
      (filtration σ.toRingEquiv (weights lengths) 2 (by decide) u) =
    WeightedUnipotentTraceCharacterR2.theta p (weights lengths) (shiftOperator lengths K)
      (shiftOperator_mem_grade lengths K) u := by
  apply Units.ext
  rw [WeightedUnipotentTraceCharacterR2.theta_apply, WeightedUnipotentTraceCharacterR2.theta_apply,
    trace_covariance]
  exact TraceAdditiveCharacterTransportR2.traceCharacter_algEquiv p K σ _

theorem normalTheta_invariant (v : normal K lengths) :
    theta K lengths p (normalAutomorphism p K lengths σ v) = theta K lengths p v :=
  theta_invariant p K lengths σ (normalSecondEquiv (weights lengths) v)

variable [Finite K]

theorem eta_invariant (u : upper K lengths) :
    eta K lengths p (filtration σ.toRingEquiv (weights lengths) 1 zero_lt_one u) = eta K lengths p u :=
  (FiniteHeisenbergDomainTransportR2.domain_values_fixed_iff (normal K lengths)
    (filtration σ.toRingEquiv (weights lengths) 1 zero_lt_one)
    (mem_normal_iff p K lengths σ) (theta K lengths p)
    (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p)).mpr
      (normalTheta_invariant p K lengths σ) u

theorem eta_domain_fixed :
    Irr.domainConjugate (filtration σ.toRingEquiv (weights lengths) 1 zero_lt_one)
      (eta K lengths p) = eta K lengths p := by
  ext u
  rw [Irr.domainConjugate_apply]
  exact eta_invariant p K lengths σ u

/-- The actual finite-field prime-power coefficient automorphism. -/
def primeFrobenius : K ≃ₐ[ZMod p] K := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K

@[simp] theorem primeFrobenius_apply (x : K) : primeFrobenius p K x = x ^ p := by
  simp only [primeFrobenius, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

def specialLinearFrobenius : MulAut (Matrix.SpecialLinearGroup (Index lengths) K) :=
  specialLinear (primeFrobenius p K).toRingEquiv

theorem specialLinearFrobenius_entry (u : Matrix.SpecialLinearGroup (Index lengths) K)
    (i j : Index lengths) : specialLinearFrobenius p K lengths u i j = (u i j) ^ p :=
  primeFrobenius_apply p K _

def filtrationFrobenius (a : ℤ) (ha : 0 < a) :=
  filtration (primeFrobenius p K).toRingEquiv (weights lengths) a ha

theorem filtrationFrobenius_entry (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K (weights lengths) a ha) (i j : Index lengths) :
    (filtrationFrobenius p K lengths a ha u).val.val i j = (u.val.val i j) ^ p :=
  primeFrobenius_apply p K _

theorem frobenius_theta_invariant (v : normal K lengths) :
    theta K lengths p (normalAutomorphism p K lengths (primeFrobenius p K) v) = theta K lengths p v :=
  normalTheta_invariant p K lengths (primeFrobenius p K) v

theorem frobenius_eta_invariant (u : upper K lengths) :
    eta K lengths p (filtrationFrobenius p K lengths 1 zero_lt_one u) = eta K lengths p u :=
  eta_invariant p K lengths (primeFrobenius p K) u

end Feit.CenteredLinearCoefficientCharactersR3

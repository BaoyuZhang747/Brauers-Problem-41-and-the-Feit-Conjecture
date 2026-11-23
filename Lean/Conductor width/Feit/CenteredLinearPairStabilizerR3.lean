import Feit.LinearMatrixConjugationR3
import Feit.CenteredSpecialLinearGraphR3
import Feit.CenteredUnipotentHeisenbergR2
import Feit.TraceAdditiveCharacterTransportR2
import Feit.FiniteHeisenbergDomainTransportR2

/-! The actual source-datum stabilizer acts on SL and the actual weighted
unipotent pair and preserves its original theta and eta. A length-one
string gives the literal factorization GL = SL times this stabilizer. -/

noncomputable section
namespace Feit.CenteredLinearPairStabilizerR3
open CenteredJordanSumR2 CenteredUnitaryDatumCorrectionR3 CenteredLinearGraphDatumR3
open CenteredSpecialLinearGraphR3 CenteredCentralizerDeterminantR3
open CenteredUnipotentHeisenbergR2 WeightedUnipotentSubgroupsR2 WeightedUnipotentSpecialLinearR2

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev stabilizer := MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ
  (sourceDatum K lengths)

def filtrationAutomorphism (s : stabilizer K lengths) (a : ℤ) (ha : 0 < a) :
    MulAut (unitSubgroup K (weights lengths) a ha) where
  toFun u := ⟨s.val * u.val * s.val⁻¹,
    (stabilizer_conjugation_mem_iff K lengths a ha s u.val).mpr u.property⟩
  invFun u := ⟨s.val⁻¹ * u.val * s.val, by
    simpa only [Subgroup.coe_inv, inv_inv] using
      (stabilizer_conjugation_mem_iff K lengths a ha s⁻¹ u.val).mpr u.property⟩
  left_inv u := by
    apply Subtype.ext
    change s.val⁻¹ * (s.val * u.val * s.val⁻¹) * s.val = u.val
    group
  right_inv u := by
    apply Subtype.ext
    change s.val * (s.val⁻¹ * u.val * s.val) * s.val⁻¹ = u.val
    group
  map_mul' u v := by
    apply Subtype.ext
    change s.val * (u.val * v.val) * s.val⁻¹ = (s.val * u.val * s.val⁻¹) * (s.val * v.val * s.val⁻¹)
    group

@[simp] theorem filtrationAutomorphism_val (s : stabilizer K lengths) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K (weights lengths) a ha) :
    (filtrationAutomorphism K lengths s a ha u).val = s.val * u.val * s.val⁻¹ := rfl

theorem specialLinear_inclusion (s : stabilizer K lengths) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K (weights lengths) a ha) :
    toSpecialLinear (weights lengths) a ha (filtrationAutomorphism K lengths s a ha u) =
      LinearMatrixConjugationR3.specialLinear s.val (toSpecialLinear (weights lengths) a ha u) := by
  apply Subtype.ext
  rfl

theorem specialLinear_mem_iff (s : stabilizer K lengths) (a : ℤ) (ha : 0 < a)
    (u : Matrix.SpecialLinearGroup (Index lengths) K) :
    LinearMatrixConjugationR3.specialLinear s.val u ∈ specialLinearSubgroup (weights lengths) a ha ↔
      u ∈ specialLinearSubgroup (weights lengths) a ha := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨filtrationAutomorphism K lengths s⁻¹ a ha v, ?_⟩
    rw [specialLinear_inclusion, hv]
    exact (LinearMatrixConjugationR3.specialLinear s.val).symm_apply_apply u
  · rintro ⟨v, rfl⟩
    exact ⟨filtrationAutomorphism K lengths s a ha v, specialLinear_inclusion K lengths s a ha v⟩

theorem mem_normal_iff (s : stabilizer K lengths) (u : upper K lengths) :
    filtrationAutomorphism K lengths s 1 zero_lt_one u ∈ normal K lengths ↔ u ∈ normal K lengths :=
  stabilizer_conjugation_mem_iff K lengths 2 (by decide) s u.val

def normalAutomorphism (s : stabilizer K lengths) : MulAut (normal K lengths) :=
  FiniteHeisenbergDomainTransportR2.restriction (normal K lengths)
    (filtrationAutomorphism K lengths s 1 zero_lt_one) (mem_normal_iff K lengths s)

theorem fixes_shift (s : stabilizer K lengths) :
    s.val.val * shiftOperator lengths K * s.val.inv = shiftOperator lengths K :=
  congrArg GradedMatrixDatumActionR3.Datum.operator (MulAction.mem_stabilizer_iff.mp s.property)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem theta_invariant (s : stabilizer K lengths) (v : normal K lengths) :
    theta K lengths p (normalAutomorphism K lengths s v) = theta K lengths p v := by
  apply Units.ext
  rw [theta, WeightedUnipotentThetaInvarianceR2.normalTheta_apply,
    WeightedUnipotentThetaInvarianceR2.normalTheta_apply]
  have h := TraceAdditiveCharacterTransportR2.matrixCharacter_conjugate_of_fixed p K s.val
    (shiftOperator lengths K) (v.val.val.val - 1) (fixes_shift K lengths s)
  have he : s.val.val * (v.val.val.val - 1) * s.val.inv =
      (normalAutomorphism K lengths s v).val.val.val - 1 := by
    change s.val.val * (v.val.val.val - 1) * s.val.inv =
      s.val.val * v.val.val.val * s.val.inv - 1
    simp only [mul_sub, sub_mul, mul_one, s.val.val_inv]
  change FiniteAdditiveCharacterFieldR2.traceCharacter p K
    (Matrix.trace (shiftOperator lengths K * ((normalAutomorphism K lengths s v).val.val.val - 1))) = _
  change FiniteAdditiveCharacterFieldR2.traceCharacter p K
    (Matrix.trace (shiftOperator lengths K * (s.val.val * (v.val.val.val - 1) * s.val.inv))) = _ at h
  rw [he] at h
  exact h

variable [Finite K]

theorem eta_invariant (s : stabilizer K lengths) (u : upper K lengths) :
    eta K lengths p (filtrationAutomorphism K lengths s 1 zero_lt_one u) = eta K lengths p u :=
  (FiniteHeisenbergDomainTransportR2.domain_values_fixed_iff (normal K lengths)
    (filtrationAutomorphism K lengths s 1 zero_lt_one) (mem_normal_iff K lengths s)
    (theta K lengths p) (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p)).mpr
      (theta_invariant K lengths p s) u

omit [Finite K] [Algebra (ZMod p) K] [Fact p.Prime] in
/-- An arbitrary GL element factors as an actual SL element followed by
an actual source-datum stabilizer element, by the proved determinant image. -/
theorem exists_specialLinear_stabilizer_factor (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    ∃ (n : Matrix.SpecialLinearGroup (Index lengths) K) (s : stabilizer K lengths),
      g = Matrix.SpecialLinearGroup.toGL n * s.val ∧
      ∀ u : Matrix.SpecialLinearGroup (Index lengths) K,
        LinearMatrixConjugationR3.specialLinear g u =
          n * LinearMatrixConjugationR3.specialLinear s.val u * n⁻¹ := by
  obtain ⟨s, hs⟩ := source_stabilizer_determinant_surjective K lengths hl hp s₀ h₀ (unitDet lengths g)
  have hs' : unitDet lengths s.val = unitDet lengths g := hs
  let z := g * s.val⁻¹
  have hz : unitDet lengths z = 1 := by
    change unitDet lengths (g * s.val⁻¹) = 1
    rw [map_mul, map_inv, hs', mul_inv_cancel]
  let n : Matrix.SpecialLinearGroup (Index lengths) K := ⟨z.val, congrArg (fun x : Kˣ => (x : K)) hz⟩
  have hn : Matrix.SpecialLinearGroup.toGL n = z := Units.ext rfl
  refine ⟨n, s, ?_, ?_⟩
  · rw [hn]
    change g = (g * s.val⁻¹) * s.val
    group
  · intro u
    have hg : g = Matrix.SpecialLinearGroup.toGL n * s.val := by rw [hn]; dsimp [z]; group
    rw [hg, LinearMatrixConjugationR3.specialLinear_mul, LinearMatrixConjugationR3.specialLinear_inner]

end Feit.CenteredLinearPairStabilizerR3

import Feit.CenteredSpecialLinearGraphR3
import Feit.WeightedGraphTraceTransportR3
import Feit.CenteredUnipotentHeisenbergR2
import Feit.FiniteHeisenbergDomainTransportR2

/-! Actual theta and eta invariance under the determinant-corrected
linear graph automorphism. The conjugator, subgroup transport and trace
identity are all proved dependencies; character invariance is not a premise. -/

noncomputable section
namespace Feit.CenteredLinearGraphCharactersR3
open CenteredJordanSumR2 GradedMatrixDatumActionR3 GradedMatrixDatumGraphR3
open CenteredUnitaryDatumCorrectionR3 CenteredSpecialLinearGraphR3
open WeightedUnipotentSubgroupsR2 WeightedGraphTraceTransportR3
open CenteredUnipotentHeisenbergR2

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1)

/-- A genuine determinant-one matrix from the proved graph construction. -/
def conjugator : (Matrix (Index lengths) (Index lengths) K)ˣ :=
  Classical.choose (exists_special_graph_conjugator K lengths hl hp s₀ h₀)

theorem conjugator_det : (conjugator K lengths hl hp s₀ h₀).val.det = 1 :=
  (Classical.choose_spec (exists_special_graph_conjugator K lengths hl hp s₀ h₀)).1

theorem conjugator_datum :
    conjugator K lengths hl hp s₀ h₀ • graph (sourceDatum K lengths) = sourceDatum K lengths :=
  (Classical.choose_spec (exists_special_graph_conjugator K lengths hl hp s₀ h₀)).2.1

theorem conjugator_shift :
    (conjugator K lengths hl hp s₀ h₀).val * (-(shiftOperator lengths K).transpose) *
      (conjugator K lengths hl hp s₀ h₀).inv = shiftOperator lengths K :=
  congrArg Datum.operator (conjugator_datum K lengths hl hp s₀ h₀)

def unitsAutomorphism : (Matrix (Index lengths) (Index lengths) K)ˣ ≃*
    (Matrix (Index lengths) (Index lengths) K)ˣ :=
  graphConjugation (conjugator K lengths hl hp s₀ h₀)

theorem unitsAutomorphism_mem_iff (a : ℤ) (ha : 0 < a)
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    unitsAutomorphism K lengths hl hp s₀ h₀ u ∈ unitSubgroup K (weights lengths) a ha ↔
      u ∈ unitSubgroup K (weights lengths) a ha := by
  rw [unitsAutomorphism, graphConjugation_apply]
  exact (Classical.choose_spec (exists_special_graph_conjugator K lengths hl hp s₀ h₀)).2.2 a ha u

def filtrationAutomorphism (a : ℤ) (ha : 0 < a) :
    unitSubgroup K (weights lengths) a ha ≃* unitSubgroup K (weights lengths) a ha where
  toFun u := ⟨unitsAutomorphism K lengths hl hp s₀ h₀ u.val,
    (unitsAutomorphism_mem_iff K lengths hl hp s₀ h₀ a ha u.val).mpr u.property⟩
  invFun u := ⟨(unitsAutomorphism K lengths hl hp s₀ h₀).symm u.val, by
    apply (unitsAutomorphism_mem_iff K lengths hl hp s₀ h₀ a ha _).mp
    simpa only [MulEquiv.apply_symm_apply] using u.property⟩
  left_inv u := by apply Subtype.ext; exact (unitsAutomorphism K lengths hl hp s₀ h₀).symm_apply_apply u.val
  right_inv u := by apply Subtype.ext; exact (unitsAutomorphism K lengths hl hp s₀ h₀).apply_symm_apply u.val
  map_mul' u v := by apply Subtype.ext; exact map_mul (unitsAutomorphism K lengths hl hp s₀ h₀) u.val v.val

@[simp] theorem filtrationAutomorphism_val (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K (weights lengths) a ha) :
    (filtrationAutomorphism K lengths hl hp s₀ h₀ a ha u).val =
      conjugator K lengths hl hp s₀ h₀ * MatrixGraphFrobeniusR3.inverseTranspose u.val *
        (conjugator K lengths hl hp s₀ h₀)⁻¹ :=
  graphConjugation_apply _ _

theorem mem_normal_iff (u : upper K lengths) :
    filtrationAutomorphism K lengths hl hp s₀ h₀ 1 zero_lt_one u ∈ normal K lengths ↔
      u ∈ normal K lengths :=
  unitsAutomorphism_mem_iff K lengths hl hp s₀ h₀ 2 (by decide) u.val

def normalAutomorphism : MulAut (normal K lengths) :=
  FiniteHeisenbergDomainTransportR2.restriction (normal K lengths)
    (filtrationAutomorphism K lengths hl hp s₀ h₀ 1 (by decide))
    (mem_normal_iff K lengths hl hp s₀ h₀)

theorem trace_invariant (u : WeightedUnipotentTraceCharacterR2.second (K := K) (weights lengths)) :
    Matrix.trace (shiftOperator lengths K *
      ((filtrationAutomorphism K lengths hl hp s₀ h₀ 2 (by decide) u).val.val - 1)) =
        Matrix.trace (shiftOperator lengths K * (u.val.val - 1)) :=
  trace_graphConjugation (weights lengths) (shiftOperator lengths K)
    (shiftOperator_mem_grade lengths K) (conjugator K lengths hl hp s₀ h₀)
    (conjugator_shift K lengths hl hp s₀ h₀) u.val u.property

variable (p : ℕ) [Fact p.Prime] [Finite K] [Algebra (ZMod p) K]

omit [Finite K] in
theorem theta_invariant (u : WeightedUnipotentTraceCharacterR2.second (K := K) (weights lengths)) :
    WeightedUnipotentTraceCharacterR2.theta p (weights lengths) (shiftOperator lengths K)
      (shiftOperator_mem_grade lengths K)
      (filtrationAutomorphism K lengths hl hp s₀ h₀ 2 (by decide) u) =
    WeightedUnipotentTraceCharacterR2.theta p (weights lengths) (shiftOperator lengths K)
      (shiftOperator_mem_grade lengths K) u := by
  apply Units.ext
  rw [WeightedUnipotentTraceCharacterR2.theta_apply, WeightedUnipotentTraceCharacterR2.theta_apply,
    trace_invariant]

omit [Finite K] in
theorem normalTheta_invariant (v : normal K lengths) :
    theta K lengths p (normalAutomorphism K lengths hl hp s₀ h₀ v) = theta K lengths p v := by
  apply Units.ext
  rw [theta, WeightedUnipotentThetaInvarianceR2.normalTheta_apply,
    WeightedUnipotentThetaInvarianceR2.normalTheta_apply]
  congr 2
  exact trace_invariant K lengths hl hp s₀ h₀
    (WeightedUnipotentThetaInvarianceR2.normalSecondEquiv (weights lengths) v)

/-- The existing genuine Heisenberg uniqueness theorem transfers the
proved theta invariance to the same actual irreducible eta. -/
theorem eta_invariant (u : upper K lengths) :
    eta K lengths p (filtrationAutomorphism K lengths hl hp s₀ h₀ 1 (by decide) u) =
      eta K lengths p u :=
  (FiniteHeisenbergDomainTransportR2.domain_values_fixed_iff (normal K lengths)
    (filtrationAutomorphism K lengths hl hp s₀ h₀ 1 (by decide))
    (mem_normal_iff K lengths hl hp s₀ h₀) (theta K lengths p)
    (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p)).mpr
      (normalTheta_invariant K lengths hl hp s₀ h₀ p) u

theorem eta_domain_fixed :
    Irr.domainConjugate (filtrationAutomorphism K lengths hl hp s₀ h₀ 1 (by decide))
      (eta K lengths p) = eta K lengths p := by
  ext u
  rw [Irr.domainConjugate_apply]
  exact eta_invariant K lengths hl hp s₀ h₀ p u

end Feit.CenteredLinearGraphCharactersR3

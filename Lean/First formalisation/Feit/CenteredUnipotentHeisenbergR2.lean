import Feit.WeightedUnipotentThetaInvarianceR2
import Feit.WeightedUnipotentLeadingQuotientR2
import Feit.CenteredShiftNonzeroR2
import Feit.CenteredJordanCommutatorFormR2
import Feit.FiniteHeisenbergCharacterR2

/-! The linear centered-string Heisenberg character on the actual weighted
matrix subgroups. The commutator radical is derived from the constructed
nondegenerate grade-one form and an actual homogeneous lift. Its witness is
scaled before applying the finite-field trace; a nonzero field element is
never assumed to have nonzero prime-field trace. No Heisenberg hypothesis
is supplied by the caller. Identification with named GL/SL subgroups is a
separate source geometry step. -/

noncomputable section
namespace Feit.CenteredUnipotentHeisenbergR2
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 WeightedTraceFunctionalR2
open WeightedUnipotentThetaInvarianceR2 CenteredJordanSumR2
open scoped commutatorElement

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem trace_commutator_component (A : Matrix (Index lengths) (Index lengths) K)
    (hA : A ∈ filtration K (weights lengths) 1)
    (Y : grade K (weights lengths) 1) :
    Matrix.trace (shiftOperator lengths K * (A * Y.val - Y.val * A)) =
      commutatorForm lengths K (component K (weights lengths) 1 A) Y := by
  rw [commutatorForm_apply]
  apply traceAgainst_eq_of_sub_mem (weights lengths) (-2) 3 (by decide) _ _ _
    (shiftOperator_mem_grade lengths K)
  have hR := sub_component_mem_next K (weights lengths) 1 A hA
  have hY := grade_le_filtration (weights lengths) 1 1 le_rfl Y.property
  have h := Submodule.sub_mem (filtration K (weights lengths) 3)
    (mul_mem_filtration (weights lengths) 2 1 _ _ hR hY)
    (mul_mem_filtration (weights lengths) 1 2 _ _ hY hR)
  convert h using 1; noncomm_ring

variable (p : ℕ) [Fact p.Prime] (K) [Finite K] [Algebra (ZMod p) K]

abbrev upper := first (K := K) (weights lengths)
abbrev normal := normalSecond (K := K) (weights lengths)

def theta : normal K lengths →* ℂˣ :=
  normalTheta p (weights lengths) (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)

omit [Finite K] in
theorem theta_invariant (u : upper K lengths) (v : normal K lengths) :
    theta K lengths p (conjugationAction (normal K lengths) u v) = theta K lengths p v :=
  normalTheta_invariant p (weights lengths) (shiftOperator lengths K)
    (shiftOperator_mem_grade lengths K) u v

omit [Finite K] in
theorem commutator_mem_normal (u v : upper K lengths) : ⁅u, v⁆ ∈ normal K lengths :=
  commutator_mem_normalSecond (weights lengths) u v

omit [Finite K] in
theorem theta_commutator_lift (u : upper K lengths) (Y : grade K (weights lengths) 1) :
    (theta K lengths p
      ⟨⁅u, leadingLift K (weights lengths) 1 (by decide) Y⁆,
        commutator_mem_normal K lengths u _⟩ : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p (Algebra.trace (ZMod p) K
        (commutatorForm lengths K
          (component K (weights lengths) 1 ((u.val : Matrix _ _ K) - 1)) Y)) := by
  unfold theta
  rw [normalTheta_commutator_apply]
  simp only [leadingLift_val, add_sub_cancel_left]
  congr 2
  exact trace_commutator_component lengths _ u.property Y

/-- The exact radical condition is derived on the original group, including
the case where grade one is zero (when the outside condition is impossible). -/
theorem theta_radical (u : upper K lengths) (hu : u ∉ normal K lengths) :
    ∃ v : upper K lengths,
      theta K lengths p ⟨⁅u, v⁆, commutator_mem_normal K lengths u v⟩ ≠ 1 := by
  classical
  let X := component K (weights lengths) 1 ((u.val : Matrix _ _ K) - 1)
  have hX : X ≠ 0 := leading_nonzero_of_not_next K (weights lengths) 1 (by decide) u hu
  have hY : ∃ Y, commutatorForm lengths K X Y ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (commutatorForm_separatingLeft lengths K X h)
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨t, ht⟩ := FiniteAdditiveCharacterFieldR2.trace_surjective p K 1
  let Y' := (t / commutatorForm lengths K X Y) • Y
  have hvalue : commutatorForm lengths K X Y' = t := by
    dsimp [Y']
    rw [map_smul]
    exact div_mul_cancel₀ t hY
  refine ⟨leadingLift K (weights lengths) 1 (by decide) Y', ?_⟩
  intro he
  have he' := congrArg (fun z : ℂˣ => (z : ℂ)) he
  rw [theta_commutator_lift] at he'
  change FiniteAdditiveCharacterFieldR2.primeCharacter p
    (Algebra.trace (ZMod p) K (commutatorForm lengths K X Y')) = 1 at he'
  rw [hvalue, ht, FiniteAdditiveCharacterFieldR2.primeCharacter_one] at he'
  exact (FiniteAdditiveCharacterFieldR2.root_primitive p).ne_one
    (Fact.out : p.Prime).one_lt he'

theorem theta_order (h : ∃ s, 2 ≤ lengths s) : orderOf (theta K lengths p) = p :=
  normalTheta_order p (weights lengths) (shiftOperator lengths K)
    (shiftOperator_mem_grade lengths K) (shiftOperator_ne_zero K lengths h)

theorem theta_field (h : ∃ s, 2 ≤ lengths s) :
    characterField (fun v => (theta K lengths p v : ℂ)) = cyclotomicField p :=
  normalTheta_field p (weights lengths) (shiftOperator lengths K)
    (shiftOperator_mem_grade lengths K) (shiftOperator_ne_zero K lengths h)

/-- The actual unique irreducible character is now constructed with all
Heisenberg hypotheses discharged by the original matrices. -/
def eta : Irr (upper K lengths) :=
  FiniteHeisenbergCharacterR2.character (normal K lengths) (theta K lengths p)
    (theta_invariant K lengths p) (commutator_mem_normal K lengths) (theta_radical K lengths p)

theorem eta_liesAbove : Irr.LiesAbove (normal K lengths).subtype
    (FiniteHeisenbergCharacterR2.line (normal K lengths) (theta K lengths p)) (eta K lengths p) :=
  FiniteHeisenbergCharacterR2.character_liesAbove _ _ _ _ _

theorem eta_on_normal (v : normal K lengths) :
    eta K lengths p (v : upper K lengths) =
      ((eta K lengths p).degree : ℂ) * (theta K lengths p v : ℂ) :=
  FiniteHeisenbergCharacterR2.character_on_normal _ _ _ _ _ v

theorem eta_off_normal (u : upper K lengths) (hu : u ∉ normal K lengths) :
    eta K lengths p u = 0 := FiniteHeisenbergCharacterR2.character_off_normal _ _ _ _ _ u hu

theorem eta_degree_sq : (eta K lengths p).degree ^ 2 = (normal K lengths).index :=
  FiniteHeisenbergCharacterR2.character_degree_sq _ _ _ _ _

theorem eta_degree_sq_card : (eta K lengths p).degree ^ 2 =
    Nat.card K ^ Module.finrank K (grade K (weights lengths) 1) :=
  (eta_degree_sq K lengths p).trans (leading_index_eq K (weights lengths) 1 (by decide))

theorem eta_field (h : ∃ s, 2 ≤ lengths s) : (eta K lengths p).field = cyclotomicField p := by
  unfold eta
  rw [FiniteHeisenbergCharacterR2.character_field, theta_field K lengths p h]

theorem exists_unique_eta (h : ∃ s, 2 ≤ lengths s) :
    ∃! χ : Irr (upper K lengths),
      Irr.LiesAbove (normal K lengths).subtype
        (FiniteHeisenbergCharacterR2.line (normal K lengths) (theta K lengths p)) χ ∧
      (∀ v : normal K lengths, χ (v : upper K lengths) = (χ.degree : ℂ) * (theta K lengths p v : ℂ)) ∧
      (∀ u : upper K lengths, u ∉ normal K lengths → χ u = 0) ∧
      χ.degree ^ 2 = (normal K lengths).index ∧ χ.field = cyclotomicField p := by
  have he := FiniteHeisenbergCharacterR2.exists_unique_with_values
    (normal K lengths) (theta K lengths p) (theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p)
  rwa [theta_field K lengths p h] at he

end Feit.CenteredUnipotentHeisenbergR2

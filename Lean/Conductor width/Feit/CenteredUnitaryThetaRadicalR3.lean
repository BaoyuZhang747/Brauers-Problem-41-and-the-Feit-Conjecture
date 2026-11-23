import Feit.CenteredUnitaryTraceCharacterR3
import Feit.CenteredUnitaryLeadingQuotientR3
import Feit.OuterActions

/-! The actual unitary U2 character inside U1, with its exact commutator
radical. Filtered matrix errors give invariance and identify commutator
values with the constructed rational alternating form. Nondegeneracy and
an actual inverse-Cayley lift detect every element outside U2. Scaling
before the prime-field trace avoids any nonzero-trace assumption. -/

noncomputable section
namespace Feit.CenteredUnitaryThetaRadicalR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryTraceFormR2
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2 WeightedTraceFunctionalR2
open scoped commutatorElement

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev upper := unitaryFiltration F K hquad lengths 1 (by decide)
abbrev normal := nextSubgroup F K hquad lengths 1 (by decide)

/-- The actual descended trace on U2, viewed as a normal subgroup of U1. -/
def normalTraceHom : normal F K hquad lengths →* Multiplicative F :=
  (CenteredUnitaryTraceHomR2.traceHom F K hquad lengths).comp
    (nextSubgroupEquiv F K hquad lengths 1 (by decide)).toMonoidHom

@[simp] theorem algebraMap_normalTraceHom (v : normal F K hquad lengths) :
    algebraMap F K (normalTraceHom F K hquad lengths v).toAdd =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (v.val.val.val - 1)) :=
  CenteredUnitaryTraceHomR2.algebraMap_traceHom F K hquad lengths
    (nextSubgroupEquiv F K hquad lengths 1 (by decide) v)

theorem commutator_mem_normal (u v : upper F K hquad lengths) :
    ⁅u, v⁆ ∈ normal F K hquad lengths := by
  refine ⟨?_, ?_⟩
  · exact (unitarySubgroup F K hquad lengths).mul_mem
      ((unitarySubgroup F K hquad lengths).mul_mem
        ((unitarySubgroup F K hquad lengths).mul_mem u.property.1 v.property.1)
        ((unitarySubgroup F K hquad lengths).inv_mem u.property.1))
      ((unitarySubgroup F K hquad lengths).inv_mem v.property.1)
  · exact WeightedUnipotentSubgroupsR2.commutator_sub_one_mem
      (CenteredJordanSumR2.weights lengths) 1 1 (by decide) (by decide)
      u.val v.val u.property.2 v.property.2

theorem normalTraceHom_invariant (u : upper F K hquad lengths)
    (v : normal F K hquad lengths) :
    normalTraceHom F K hquad lengths (conjugationAction (normal F K hquad lengths) u v) =
      normalTraceHom F K hquad lengths v := by
  apply Multiplicative.toAdd.injective
  apply (algebraMap F K).injective
  rw [algebraMap_normalTraceHom, algebraMap_normalTraceHom]
  change traceAgainst (CenteredJordanSumR2.shiftOperator lengths K)
    ((u.val * v.val.val * u.val⁻¹).val - 1) =
      traceAgainst (CenteredJordanSumR2.shiftOperator lengths K) (v.val.val.val - 1)
  apply traceAgainst_eq_of_sub_mem (CenteredJordanSumR2.weights lengths) (-2) 3
    (by decide) _ _ _ (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)
  have h := WeightedUnipotentSubgroupsR2.conjugation_difference_mem
    (CenteredJordanSumR2.weights lengths) 1 2 (by decide)
    u.val v.val.val u.property.2 v.property.2
  convert h using 1 <;> abel

/-- Only degree-one components contribute to the trace of the bracket. -/
theorem trace_commutator_components
    (A B : Matrix (CenteredJordanSumR2.Index lengths) (CenteredJordanSumR2.Index lengths) K)
    (hA : A ∈ filtration K (CenteredJordanSumR2.weights lengths) 1)
    (hB : B ∈ filtration K (CenteredJordanSumR2.weights lengths) 1) :
    Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (A * B - B * A)) =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K *
        ((component K (CenteredJordanSumR2.weights lengths) 1 A).val *
            (component K (CenteredJordanSumR2.weights lengths) 1 B).val -
          (component K (CenteredJordanSumR2.weights lengths) 1 B).val *
            (component K (CenteredJordanSumR2.weights lengths) 1 A).val)) := by
  let w := CenteredJordanSumR2.weights lengths
  let X := (component K w 1 A).val
  let Y := (component K w 1 B).val
  have hR := sub_component_mem_next K w 1 A hA
  have hT := sub_component_mem_next K w 1 B hB
  have hX := grade_le_filtration w 1 1 le_rfl (component K w 1 A).property
  have hY := grade_le_filtration w 1 1 le_rfl (component K w 1 B).property
  apply traceAgainst_eq_of_sub_mem w (-2) 3 (by decide) _ _ _
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)
  have h := Submodule.sub_mem (filtration K w 3)
    (Submodule.add_mem (filtration K w 3)
      (mul_mem_filtration w 2 1 _ _ hR hB)
      (mul_mem_filtration w 1 2 _ _ hX hT))
    (Submodule.add_mem (filtration K w 3)
      (mul_mem_filtration w 2 1 _ _ hT hA)
      (mul_mem_filtration w 1 2 _ _ hY hR))
  convert h using 1 <;> noncomm_ring

/-- The group commutator has exactly the constructed rational form value. -/
theorem normalTraceHom_commutator (u v : upper F K hquad lengths) :
    (normalTraceHom F K hquad lengths
      ⟨⁅u, v⁆, commutator_mem_normal F K hquad lengths u v⟩).toAdd =
      commutatorForm F K hquad lengths
        (leadingHom F K hquad lengths 1 (by decide) u).toAdd
        (leadingHom F K hquad lengths 1 (by decide) v).toAdd := by
  apply (algebraMap F K).injective
  rw [algebraMap_normalTraceHom, algebraMap_commutatorForm]
  change Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * ((⁅u.val, v.val⁆).val - 1)) = _
  have he := traceAgainst_eq_of_sub_mem (CenteredJordanSumR2.weights lengths) (-2) 3
    (by decide) (CenteredJordanSumR2.shiftOperator lengths K) _ _
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)
    (WeightedUnipotentSubgroupsR2.commutator_error_mem
      (CenteredJordanSumR2.weights lengths) 1 1 (by decide) (by decide)
      u.val v.val u.property.2 v.property.2)
  exact he.trans (trace_commutator_components K lengths
    (u.val.val - 1) (v.val.val - 1) u.property.2 v.property.2)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The same constructed theta, on the actual normal subgroup of U1. -/
def theta : normal F K hquad lengths →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F).comp
    (normalTraceHom F K hquad lengths)

@[simp] theorem theta_apply (v : normal F K hquad lengths) :
    (theta F K hquad lengths p v : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p
        (Algebra.trace (ZMod p) F (normalTraceHom F K hquad lengths v).toAdd) := by
  change (FiniteAdditiveCharacterFieldR2.linearCharacter p (Algebra.trace (ZMod p) F)
    (normalTraceHom F K hquad lengths v) : ℂ) = _
  rw [FiniteAdditiveCharacterFieldR2.linearCharacter_apply]
  rfl

theorem theta_invariant (u : upper F K hquad lengths) (v : normal F K hquad lengths) :
    theta F K hquad lengths p (conjugationAction (normal F K hquad lengths) u v) =
      theta F K hquad lengths p v := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
    (normalTraceHom F K hquad lengths _) = _
  rw [normalTraceHom_invariant]
  rfl

theorem theta_commutator_apply (u v : upper F K hquad lengths) :
    (theta F K hquad lengths p
      ⟨⁅u, v⁆, commutator_mem_normal F K hquad lengths u v⟩ : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p (Algebra.trace (ZMod p) F
        (commutatorForm F K hquad lengths
          (leadingHom F K hquad lengths 1 (by decide) u).toAdd
          (leadingHom F K hquad lengths 1 (by decide) v).toAdd)) := by
  rw [theta_apply, normalTraceHom_commutator]

/-- Every element outside the actual U2 has a detected group commutator. -/
theorem theta_radical (u : upper F K hquad lengths) (hu : u ∉ normal F K hquad lengths) :
    ∃ v : upper F K hquad lengths,
      theta F K hquad lengths p ⟨⁅u, v⁆, commutator_mem_normal F K hquad lengths u v⟩ ≠ 1 := by
  classical
  let X := (leadingHom F K hquad lengths 1 (by decide) u).toAdd
  have hX : X ≠ 0 := leading_nonzero_of_not_next F K hquad lengths 1 (by decide) u hu
  have hY : ∃ Y, commutatorForm F K hquad lengths X Y ≠ 0 := by
    by_contra h
    push Not at h
    exact hX ((commutatorForm_nondegenerate F K hquad lengths).1 X h)
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨t, ht⟩ := FiniteAdditiveCharacterFieldR2.trace_surjective p F 1
  let Y' := (t / commutatorForm F K hquad lengths X Y) • Y
  have hvalue : commutatorForm F K hquad lengths X Y' = t := by
    dsimp [Y']
    rw [map_smul]
    exact div_mul_cancel₀ t hY
  refine ⟨leadingLift F K hquad lengths 1 (by decide) Y', ?_⟩
  intro he
  have he' := congrArg (fun z : ℂˣ => (z : ℂ)) he
  rw [theta_commutator_apply, leadingHom_lift] at he'
  change FiniteAdditiveCharacterFieldR2.primeCharacter p
    (Algebra.trace (ZMod p) F (commutatorForm F K hquad lengths X Y')) = 1 at he'
  rw [hvalue, ht, FiniteAdditiveCharacterFieldR2.primeCharacter_one] at he'
  exact (FiniteAdditiveCharacterFieldR2.root_primitive p).ne_one
    (Fact.out : p.Prime).one_lt he'

/-- The radical is exactly the actual U2, in both inclusions. -/
theorem mem_normal_iff_commutator_theta (u : upper F K hquad lengths) :
    u ∈ normal F K hquad lengths ↔ ∀ v : upper F K hquad lengths,
      theta F K hquad lengths p ⟨⁅u, v⁆, commutator_mem_normal F K hquad lengths u v⟩ = 1 := by
  constructor
  · intro hu v
    have hz : (leadingHom F K hquad lengths 1 (by decide) u).toAdd = 0 := by
      rw [(leadingHom_eq_one_iff F K hquad lengths 1 (by decide) u).mpr hu]
      rfl
    apply Units.ext
    rw [theta_commutator_apply, hz, map_zero, LinearMap.zero_apply, map_zero]
    exact (FiniteAdditiveCharacterFieldR2.primeCharacter p).map_zero_eq_one
  · intro h
    by_contra hu
    obtain ⟨v, hv⟩ := theta_radical F K hquad lengths p u hu
    exact hv (h v)

theorem theta_order (hsupport : ∃ s, 2 ≤ lengths s) :
    orderOf (theta F K hquad lengths p) = p := by
  change orderOf ((CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths).comp
    (nextSubgroupEquiv F K hquad lengths 1 (by decide)).toMonoidHom) = p
  rw [ComplementQuotientLines.orderOf_comp_of_surjective _
    (nextSubgroupEquiv F K hquad lengths 1 (by decide)).surjective,
    CenteredUnitaryTraceCharacterR3.theta_order p F K hquad lengths hsupport]

theorem theta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    characterField (fun v => (theta F K hquad lengths p v : ℂ)) = cyclotomicField p := by
  change characterField ((fun v => (CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths v : ℂ)) ∘
    nextSubgroupEquiv F K hquad lengths 1 (by decide)) = _
  rw [characterField_comp_eq_of_surjective _ _
    (nextSubgroupEquiv F K hquad lengths 1 (by decide)).surjective,
    CenteredUnitaryTraceCharacterR3.theta_field p F K hquad lengths hsupport]

end Feit.CenteredUnitaryThetaRadicalR3

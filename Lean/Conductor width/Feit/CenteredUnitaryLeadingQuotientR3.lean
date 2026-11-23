import Feit.CenteredUnitaryLeadingProjectionR3
import Feit.WeightedUnipotentLeadingQuotientR2
import Feit.QuadraticSkewDimensionR2

/-! The leading quotient of the actual signed unitary positive-weight groups.
The leading homomorphism uses the literal component of u-1. Surjectivity is
proved using the constructed inverse Cayley map on rational skew grades. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace Feit.CenteredUnitaryFiltrationR2

private def quotientEquivFromKernel {G H : Type*} [Group G] [Group H]
    (f : G →* H) (N : Subgroup G) [N.Normal]
    (hker : f.ker = N) (hsurj : Function.Surjective f) : G ⧸ N ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

open QuadraticFiniteFieldTraceOneR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open WeightedMatrixFiltrationR2 MatrixWeightTracePairingR2 CenteredUnitaryTraceFormR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Literal leading component, valued in the actual rational skew grade. -/
def leadingHom (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths a ha →*
      Multiplicative (rationalGrade F K hquad lengths a) where
  toFun u := Multiplicative.ofAdd
    ⟨component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1),
      CenteredUnitaryLeadingProjectionR3.component_sub_one_mem_rationalGrade
        F K hquad lengths a ha u⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change component K (CenteredJordanSumR2.weights lengths) a (1 - 1) = 0
    simp only [sub_self, map_zero]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change component K (CenteredJordanSumR2.weights lengths) a
        ((u.val * v.val).val - 1) =
      component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) +
        component K (CenteredJordanSumR2.weights lengths) a (v.val.val - 1)
    rw [WeightedUnipotentSubgroupsR2.mul_sub_one_identity, map_add, map_add]
    have hprod := mul_mem_filtration (CenteredJordanSumR2.weights lengths) a a _ _
      u.property.2 v.property.2
    have hz := component_zero_of_mem_next K (CenteredJordanSumR2.weights lengths) a _
      (filtration_antitone _ (by omega : a + 1 ≤ a + a) hprod)
    rw [hz, add_zero]

@[simp] theorem leadingHom_apply (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (leadingHom F K hquad lengths a ha u).toAdd.val =
      component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) := rfl

/-- An actual unitary lift of every rational homogeneous skew matrix. -/
def leadingLift (a : ℤ) (ha : 0 < a)
    (x : rationalGrade F K hquad lengths a) :
    unitaryFiltration F K hquad lengths a ha :=
  uncayleyUnitInFiltration F K hquad lengths a ha x.val.val
    (grade_le_filtration _ a a le_rfl x.val.property)
    (show IsHSkew F K hquad lengths x.val.val from congrArg Subtype.val x.property)

@[simp] theorem leadingLift_val (a : ℤ) (ha : 0 < a)
    (x : rationalGrade F K hquad lengths a) :
    (leadingLift F K hquad lengths a ha x).val.val =
      sourceUncayley F K hquad lengths x.val.val :=
  uncayleyUnitInFiltration_val F K hquad lengths a ha x.val.val _ _

@[simp] theorem leadingHom_lift (a : ℤ) (ha : 0 < a)
    (x : rationalGrade F K hquad lengths a) :
    leadingHom F K hquad lengths a ha (leadingLift F K hquad lengths a ha x) =
      Multiplicative.ofAdd x := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [leadingHom_apply]
  exact (uncayleyUnitInFiltration_component F K hquad lengths a ha x.val.val
    (grade_le_filtration _ a a le_rfl x.val.property)
    (show IsHSkew F K hquad lengths x.val.val from congrArg Subtype.val x.property)).trans
      (component_grade K _ a x.val)

theorem leadingHom_surjective (a : ℤ) (ha : 0 < a) :
    Function.Surjective (leadingHom F K hquad lengths a ha) := by
  intro x
  exact ⟨leadingLift F K hquad lengths a ha x.toAdd,
    leadingHom_lift F K hquad lengths a ha x.toAdd⟩

/-- The next actual unitary filtration subgroup, inside the current one. -/
def nextSubgroup (a : ℤ) (ha : 0 < a) :
    Subgroup (unitaryFiltration F K hquad lengths a ha) :=
  (unitaryFiltration F K hquad lengths (a + 1) (by omega)).subgroupOf
    (unitaryFiltration F K hquad lengths a ha)

theorem leadingHom_eq_one_iff (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    leadingHom F K hquad lengths a ha u = 1 ↔ u ∈ nextSubgroup F K hquad lengths a ha := by
  constructor
  · intro h
    have hz := congrArg (fun x : Multiplicative (rationalGrade F K hquad lengths a) =>
      x.toAdd.val) h
    change component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) = 0 at hz
    exact ⟨u.property.1,
      (component_eq_zero_iff_mem_next K _ a _ u.property.2).mp hz⟩
  · intro h
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) = 0
    exact component_zero_of_mem_next K _ a _ h.2

theorem leadingHom_ker (a : ℤ) (ha : 0 < a) :
    (leadingHom F K hquad lengths a ha).ker = nextSubgroup F K hquad lengths a ha := by
  ext u
  exact leadingHom_eq_one_iff F K hquad lengths a ha u

instance nextSubgroup_normal (a : ℤ) (ha : 0 < a) :
    (nextSubgroup F K hquad lengths a ha).Normal := by
  rw [← leadingHom_ker F K hquad lengths a ha]
  infer_instance

/-- This equivalence keeps the same actual matrix unit in the next group. -/
def nextSubgroupEquiv (a : ℤ) (ha : 0 < a) :
    nextSubgroup F K hquad lengths a ha ≃*
      unitaryFiltration F K hquad lengths (a + 1) (by omega) :=
  Subgroup.subgroupOfEquivOfLe
    (unitaryFiltration_antitone F K hquad lengths a (a + 1) ha (by omega) (by omega))

@[simp] theorem nextSubgroupEquiv_val (a : ℤ) (ha : 0 < a)
    (u : nextSubgroup F K hquad lengths a ha) :
    (nextSubgroupEquiv F K hquad lengths a ha u).val = u.val.val := rfl

/-- The group quotient is the additive rational homogeneous grade. -/
def leadingQuotientEquiv (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths a ha ⧸ nextSubgroup F K hquad lengths a ha ≃*
      Multiplicative (rationalGrade F K hquad lengths a) :=
  quotientEquivFromKernel
    (G := unitaryFiltration F K hquad lengths a ha)
    (H := Multiplicative (rationalGrade F K hquad lengths a))
    (leadingHom F K hquad lengths a ha)
    (nextSubgroup F K hquad lengths a ha) (leadingHom_ker F K hquad lengths a ha)
    (leadingHom_surjective F K hquad lengths a ha)

theorem leading_nonzero_of_not_next (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha)
    (hu : u ∉ nextSubgroup F K hquad lengths a ha) :
    (leadingHom F K hquad lengths a ha u).toAdd ≠ 0 := by
  intro hz
  apply hu
  apply (leadingHom_eq_one_iff F K hquad lengths a ha u).mp
  exact Multiplicative.toAdd.injective hz

/-- Exact index of the genuine next unitary subgroup, from the constructed quotient. -/
theorem leading_index_eq (a : ℤ) (ha : 0 < a) :
    (nextSubgroup F K hquad lengths a ha).index =
      Nat.card F ^ Module.finrank F (rationalGrade F K hquad lengths a) := by
  let : Finite K := finite_extension F K hquad
  calc
    (nextSubgroup F K hquad lengths a ha).index =
        Nat.card (unitaryFiltration F K hquad lengths a ha ⧸
          nextSubgroup F K hquad lengths a ha) := Subgroup.index_eq_card _
    _ = Nat.card (Multiplicative (rationalGrade F K hquad lengths a)) :=
      Nat.card_congr (leadingQuotientEquiv F K hquad lengths a ha).toEquiv
    _ = Nat.card (rationalGrade F K hquad lengths a) := Nat.card_congr Multiplicative.toAdd
    _ = Nat.card F ^ Module.finrank F (rationalGrade F K hquad lengths a) :=
      by rw [Module.natCard_eq_pow_finrank (K := F)]

theorem leading_index_eq_geometric (a : ℤ) (ha : 0 < a) :
    (nextSubgroup F K hquad lengths a ha).index =
      Nat.card F ^ Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) a) := by
  rw [leading_index_eq, QuadraticSkewDimensionR2.centered_unitary_finrank]

end Feit.CenteredUnitaryFiltrationR2

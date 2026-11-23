import Feit.CenteredUnitaryLeadingQuotientR3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup

/-! Finite counts for the genuine signed unitary positive-weight groups.
The complete group count uses the proved filtered Cayley bijection; the
successive index uses the actual group homomorphism and its exact kernel. -/

noncomputable section
namespace Feit.CenteredUnitaryFiltrationR2

open QuadraticFiniteFieldTraceOneR2 CenteredSkewGradeProjectionR3
open CenteredUnitaryTraceFormR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Actual rational filtered vector space and group are bijective by Cayley. -/
def rationalFiltrationEquivUnitaryFiltration (a : ℤ) (ha : 0 < a) :
    rationalFiltration F K hquad lengths a ≃ unitaryFiltration F K hquad lengths a ha :=
  skewFiltrationEquivUnitaryFiltration F K hquad lengths a ha

theorem finite_unitaryFiltration (a : ℤ) (ha : 0 < a) :
    Finite (unitaryFiltration F K hquad lengths a ha) := by
  let : Finite K := finite_extension F K hquad
  infer_instance

/-- The whole unitary filtered group has the cardinality of its genuine
rational skew filtration, not the larger space of all K matrices. -/
theorem card_unitaryFiltration (a : ℤ) (ha : 0 < a) :
    Nat.card (unitaryFiltration F K hquad lengths a ha) =
      Nat.card F ^ Module.finrank F (rationalFiltration F K hquad lengths a) := by
  let : Finite K := finite_extension F K hquad
  calc
    Nat.card (unitaryFiltration F K hquad lengths a ha) =
        Nat.card (rationalFiltration F K hquad lengths a) :=
      Nat.card_congr (rationalFiltrationEquivUnitaryFiltration F K hquad lengths a ha).symm
    _ = _ := Module.natCard_eq_pow_finrank (K := F)

theorem exists_prime_power_card (p : ℕ) [CharP F p] (a : ℤ) (ha : 0 < a) :
    ∃ e : ℕ, Nat.card (unitaryFiltration F K hquad lengths a ha) = p ^ e := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨f, _, hcard⟩ := FiniteField.card F p
  refine ⟨(f : ℕ) * Module.finrank F (rationalFiltration F K hquad lengths a), ?_⟩
  rw [card_unitaryFiltration, Nat.card_eq_fintype_card, hcard, pow_mul]

theorem isPGroup_unitaryFiltration (p : ℕ) [CharP F p] (a : ℤ) (ha : 0 < a) :
    IsPGroup p (unitaryFiltration F K hquad lengths a ha) := by
  obtain ⟨e, he⟩ := exists_prime_power_card F K hquad lengths p a ha
  exact IsPGroup.of_card he

theorem isPGroup_nextSubgroup (p : ℕ) [CharP F p] (a : ℤ) (ha : 0 < a) :
    IsPGroup p (nextSubgroup F K hquad lengths a ha) :=
  (isPGroup_unitaryFiltration F K hquad lengths p a ha).to_subgroup _

theorem isPGroup_leadingQuotient (p : ℕ) [CharP F p] (a : ℤ) (ha : 0 < a) :
    IsPGroup p (unitaryFiltration F K hquad lengths a ha ⧸
      nextSubgroup F K hquad lengths a ha) :=
  (isPGroup_unitaryFiltration F K hquad lengths p a ha).to_quotient _

theorem card_leadingQuotient (a : ℤ) (ha : 0 < a) :
    Nat.card (unitaryFiltration F K hquad lengths a ha ⧸
      nextSubgroup F K hquad lengths a ha) =
      Nat.card F ^ Module.finrank F (rationalGrade F K hquad lengths a) := by
  rw [← Subgroup.index_eq_card]
  exact leading_index_eq F K hquad lengths a ha

/-- Nonzero rational homogeneous data gives distinct actual unitary lifts. -/
theorem nontrivial_of_rationalGrade (a : ℤ) (ha : 0 < a)
    (x : rationalGrade F K hquad lengths a) (hx : x ≠ 0) :
    Nontrivial (unitaryFiltration F K hquad lengths a ha) := by
  refine ⟨⟨leadingLift F K hquad lengths a ha x,
    leadingLift F K hquad lengths a ha 0, ?_⟩⟩
  intro h
  have hh := congrArg (leadingHom F K hquad lengths a ha) h
  rw [leadingHom_lift, leadingHom_lift] at hh
  exact hx (Multiplicative.ofAdd.injective hh)

end Feit.CenteredUnitaryFiltrationR2

import Feit.SpecialLinearPolynomialSchemeR8
import Mathlib.GroupTheory.OrderOfElement

/-! Exact composition powers of the genuine polynomial SL scheme word.
A positive even permutation period removes graph and reindex factors.
This is a scheme morphism equality, not an inference from rational points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Feit.SpecialLinearPolynomialPeriodR8
open SpecialLinearPolynomialSchemeR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)

def reindexHom : Equiv.Perm I →* End G where
  toFun e := reindex K I e
  map_one' := reindex_identity K I
  map_mul' e f := (reindex_comp K I f e).symm

theorem power_iterate (r s : ℕ) :
    (End.of (power K I p r))^s=End.of (power K I p (r*s)) := by
  induction s with
  | zero => simp only [pow_zero,Nat.mul_zero]; exact (power_zero K I p).symm
  | succ s ih =>
    rw [pow_succ,ih,Nat.mul_succ,power_add]
    rfl

theorem graph_square : (End.of (graph K I))^2=1 := by
  rw [pow_two]
  exact graph_involution K I

theorem reindex_period (e : Equiv.Perm I) :
    (End.of (reindex K I e))^(2*orderOf e)=1 := by
  change (reindexHom K I e)^(2*orderOf e)=1
  rw [←map_pow,Nat.mul_comm 2,pow_mul,pow_orderOf_eq_one,one_pow,map_one]

theorem optionalGraph_period (e : Equiv.Perm I) (b : Bool) :
    (if b then End.of (graph K I) else (1 : End G))^(2*orderOf e)=1 := by
  cases b
  · exact one_pow _
  · change (End.of (graph K I))^(2*orderOf e)=1
    rw [pow_mul,graph_square,one_pow]

theorem word_as_product (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    (End.of (word K I p r b e))=
      (End.of (reindex K I e))*(if b then End.of (graph K I) else 1)*(End.of (power K I p r)) := rfl

theorem word_period (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    (End.of (word K I p r b e))^(2*orderOf e)=End.of (power K I p (r*(2*orderOf e))) := by
  have hrg : Commute (End.of (reindex K I e)) (if b then End.of (graph K I) else 1) := by
    cases b
    · exact Commute.one_right _
    · exact graph_reindex K I e
  have hrp : Commute (End.of (reindex K I e)) (End.of (power K I p r)) :=
    (reindex_power K I p r e).symm
  have hgp : Commute (if b then End.of (graph K I) else (1 : End G)) (End.of (power K I p r)) := by
    cases b
    · exact Commute.one_left _
    · exact (graph_power K I p r).symm
  rw [word_as_product, (hrp.mul_left hgp).mul_pow,hrg.mul_pow,
    reindex_period,optionalGraph_period,one_mul,one_mul,power_iterate]

theorem period_positive (e : Equiv.Perm I) : 0 < 2*orderOf e :=
  Nat.mul_pos (by decide) (orderOf_pos e)

theorem exists_positive_power (r : ℕ) (hr : 0 < r) (b : Bool) (e : Equiv.Perm I) :
    ∃m : ℕ,0 < m ∧ 0 < r*m ∧
      (End.of (word K I p r b e))^m=End.of (power K I p (r*m)) :=
  ⟨2*orderOf e,period_positive I e,Nat.mul_pos hr (period_positive I e),
    word_period K I p r b e⟩
end Feit.SpecialLinearPolynomialPeriodR8

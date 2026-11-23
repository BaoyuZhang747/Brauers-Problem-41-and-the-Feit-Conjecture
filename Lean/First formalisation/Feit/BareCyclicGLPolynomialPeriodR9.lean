import Feit.TypeATorusForwardConjugationR8
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Function.Iterate

/-! A genuine positive polynomial Frobenius power for bare cyclic GL words
with a common positive prime-power step. Both value and inverse entries are
tracked by one finite coordinate permutation. All identities hold over every
commutative coefficient algebra; no inverse Frobenius or torus-only inference
is used. Inner-frame transport and original-source recognition are separate. -/
noncomputable section
open scoped Classical
open Matrix
namespace Feit.BareCyclicGLPolynomialPeriodR9

variable (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

abbrev Coordinate := J × Bool × I × I

/-- Pullback of matrix value/inverse coordinates by the actual bare word. -/
def coordinateStep (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I) :
    Equiv.Perm (Coordinate J I) where
  toFun c := (s c.1, Bool.xor c.2.1 (b c.1),
    if b c.1 then ((e c.1).symm c.2.2.2, (e c.1).symm c.2.2.1)
      else ((e c.1).symm c.2.2.1, (e c.1).symm c.2.2.2))
  invFun c := ((s.symm c.1), Bool.xor c.2.1 (b (s.symm c.1)),
    if b (s.symm c.1) then (e (s.symm c.1) c.2.2.2, e (s.symm c.1) c.2.2.1)
      else (e (s.symm c.1) c.2.2.1, e (s.symm c.1) c.2.2.2))
  left_inv := by
    rintro ⟨j,t,i,h⟩
    cases hb : b j <;> cases t <;> simp [hb]
  right_inv := by
    rintro ⟨j,t,i,h⟩
    cases hb : b (s.symm j) <;> cases t <;> simp [hb]

def entry (A : Type) [CommRing A] (g : J → GeneralLinearGroup I A)
    (c : Coordinate J I) : A :=
  if c.2.1 then (g c.1).inv c.2.2.1 c.2.2.2 else (g c.1).val c.2.2.1 c.2.2.2

theorem entry_injective (A : Type) [CommRing A] :
    Function.Injective (entry J I A) := by
  intro g h hgh
  funext j
  apply Units.ext
  ext i a
  exact congrFun hgh (j,false,i,a)

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- At target j, read source s(j), then apply its literal graph/permutation word. -/
def bare (k : ℕ) (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I)
    (A : Type) [CommRing A] [Algebra K A]
    (g : J → GeneralLinearGroup I A) : J → GeneralLinearGroup I A := fun j =>
  TypeATorusForwardConjugationR8.matrixWord K I p k (b j) (e j) A (g (s j))

theorem matrixWord_reindex (k : ℕ) (b : Bool) (e : Equiv.Perm I)
    (A : Type) [CommRing A] [Algebra K A] (g : GeneralLinearGroup I A) :
    TypeATorusForwardConjugationR8.matrixWord K I p k b e A g =
      Units.mapEquiv (Matrix.reindexRingEquiv A e).toMulEquiv
        (MatrixSemilinearBaseChangeR8.word I A
          (SpecialLinearPolynomialActionsR8.scalarPower K p k A) b g) := by
  exact (MatrixPermutationConjugationR3.reindex_units_eq_conjugation A e _).symm

theorem entry_bare (k : ℕ) (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I)
    (A : Type) [CommRing A] [Algebra K A]
    (g : J → GeneralLinearGroup I A) (c : Coordinate J I) :
    entry J I A (bare J I K p k s b e A g) c =
      (entry J I A g (coordinateStep J I s b e c))^(p^k) := by
  rcases c with ⟨j,t,i,h⟩
  cases t <;> cases hb : b j <;>
    simp only [bare, entry, coordinateStep, Equiv.coe_fn_mk, hb, matrixWord_reindex]
  all_goals rfl

theorem entry_power (t : ℕ) (A : Type) [CommRing A] [Algebra K A]
    (g : J → GeneralLinearGroup I A) (c : Coordinate J I) :
    entry J I A (fun j => GeneralLinearGroup.map
      (SpecialLinearPolynomialActionsR8.scalarPower K p t A) (g j)) c =
        (entry J I A g c)^(p^t) := by
  rcases c with ⟨j,b,i,h⟩
  cases b <;> rfl

theorem entry_iterate (k : ℕ) (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I)
    (A : Type) [CommRing A] [Algebra K A]
    (m : ℕ) (g : J → GeneralLinearGroup I A) (c : Coordinate J I) :
    entry J I A ((bare J I K p k s b e A)^[m] g) c =
      (entry J I A g (((coordinateStep J I s b e)^m) c))^(p^(k*m)) := by
  induction m generalizing c with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_apply,
      Nat.mul_zero, pow_one]
  | succ m ih =>
    calc
      _ = (entry J I A ((bare J I K p k s b e A)^[m] g)
          (coordinateStep J I s b e c))^(p^k) := by
        rw [Function.iterate_succ_apply', entry_bare]
      _ = ((entry J I A g (((coordinateStep J I s b e)^m)
          (coordinateStep J I s b e c)))^(p^(k*m)))^(p^k) := by rw [ih]
      _ = _ := by
        rw [pow_succ, Equiv.Perm.mul_apply, Nat.mul_succ, pow_add]
        exact (pow_mul _ _ _).symm

/-- This exponent depends only on the finite coordinate permutation, not on A. -/
def period (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I) : ℕ :=
  orderOf (coordinateStep J I s b e)

theorem period_pos (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I) :
    0 < period J I s b e := orderOf_pos _

theorem bare_period (k : ℕ) (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I)
    (A : Type) [CommRing A] [Algebra K A] (g : J → GeneralLinearGroup I A) :
    (bare J I K p k s b e A)^[period J I s b e] g =
      fun j => GeneralLinearGroup.map
        (SpecialLinearPolynomialActionsR8.scalarPower K p (k*period J I s b e) A) (g j) := by
  apply entry_injective J I A
  funext c
  rw [entry_iterate, entry_power]
  simp only [period, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Uniform all-coefficient-algebra positive-power guard, on actual GL matrices. -/
theorem exists_positive_power (k : ℕ) (hk : 0<k)
    (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I) :
    ∃m t : ℕ, 0<m ∧ 0<t ∧
      ∀(A : Type) [CommRing A] [Algebra K A] (g : J → GeneralLinearGroup I A),
        (bare J I K p k s b e A)^[m] g =
          fun j => GeneralLinearGroup.map
            (SpecialLinearPolynomialActionsR8.scalarPower K p t A) (g j) :=
  ⟨period J I s b e, k*period J I s b e, period_pos J I s b e,
    Nat.mul_pos hk (period_pos J I s b e), bare_period J I K p k s b e⟩

end Feit.BareCyclicGLPolynomialPeriodR9

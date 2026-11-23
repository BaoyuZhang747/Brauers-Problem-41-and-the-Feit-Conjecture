import Feit.BareCyclicGLPolynomialPeriodR9
import Feit.TypeAReferenceTorusReturnR9

/-! Genuine all-algebra GL matrix-word composition and ordered return.
The internal arrows followed by the graph-adjusted wrap give the original E;
the opposite order with inverse local permutations gives E inverse. No
commutation of E with the internal v, or inverse Frobenius on A, is used. -/
noncomputable section
namespace Feit.TypeAMatrixWordReturnR9
open Matrix TypeATorusForwardConjugationR8 TypeAReferenceTorusReturnR9
open WeightCentralizerActionPowersR7 TypeAPrimeGraphWrapChartsR9

private theorem graphSign_injective : Function.Injective graphSign := by
  intro a b h
  cases a <;> cases b
  · rfl
  · norm_num [graphSign] at h
  · norm_num [graphSign] at h
  · rfl

theorem graph_power_succ (b : Bool) (n : ℕ) :
    Bool.xor b (powerGraph b n)=powerGraph b (n+1) := by
  apply graphSign_injective
  rw [graphSign_xor,graphSign_powerGraph,graphSign_powerGraph,pow_succ']

theorem wrap_graph_total (n : ℕ) (b epsilon : Bool) :
    Bool.xor (wrapGraph (n+1) b epsilon) (powerGraph b n)=epsilon := by
  apply graphSign_injective
  rw [graphSign_xor,graphSign_powerGraph,graphSign_wrap]

variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (A : Type) [CommRing A] [Algebra L A]

/-- Composition retains the literal permutation product and adds coefficient exponents. -/
theorem matrixWord_comp (t u : ℕ) (b c : Bool) (e f : Equiv.Perm I)
    (g : GeneralLinearGroup I A) :
    matrixWord L I p t b e A (matrixWord L I p u c f A g)=
      matrixWord L I p (t+u) (Bool.xor b c) (e*f) A g := by
  cases b <;> cases c <;>
    simp only [BareCyclicGLPolynomialPeriodR9.matrixWord_reindex]
  all_goals
    apply Units.ext
    ext i j
    change ((_ : A)^(p^u))^(p^t)=(_ : A)^(p^(t+u))
    rw [←pow_mul,pow_add,Nat.mul_comm (p^u) (p^t)]
    rfl

theorem matrixWord_zero (g : GeneralLinearGroup I A) :
    matrixWord L I p 0 false 1 A g=g := by
  rw [BareCyclicGLPolynomialPeriodR9.matrixWord_reindex]
  apply Units.ext
  ext i j
  change (g.val i j)^(p^0)=g.val i j
  simp

theorem matrixWord_iterate (k n : ℕ) (b : Bool) (v : Equiv.Perm I)
    (g : GeneralLinearGroup I A) :
    (matrixWord L I p k b v A)^[n] g=
      matrixWord L I p (k*n) (powerGraph b n) (v^n) A g := by
  induction n with
  | zero =>
    have hz : powerGraph b 0=false := powerGraph_even b 0 ⟨0,rfl⟩
    simpa only [Function.iterate_zero_apply,Nat.mul_zero,pow_zero,hz] using
      (matrixWord_zero L I p A g).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,matrixWord_comp,graph_power_succ,pow_succ']
    congr 1
    simp only [Nat.mul_succ,Nat.add_comm]

/-- The literal primal wrap follows all internal arrows on every GL matrix. -/
theorem primal_return (k n : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
    (g : GeneralLinearGroup I A) :
    matrixWord L I p k (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹) A
      ((matrixWord L I p k b v A)^[n] g)=
    matrixWord L I p (k*(n+1)) epsilon E A g := by
  rw [matrixWord_iterate,matrixWord_comp,wrap_graph_total]
  have he : (E*(v^n)⁻¹)*(v^n)=E := by group
  rw [he]
  congr 1
  simp only [Nat.mul_succ,Nat.add_comm]

/-- The opposite return reverses the arrows and inverts each local permutation. -/
theorem dual_return (k n : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
    (g : GeneralLinearGroup I A) :
    (matrixWord L I p k b v.symm A)^[n]
      (matrixWord L I p k (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹).symm A g)=
    matrixWord L I p (k*(n+1)) epsilon E.symm A g := by
  rw [matrixWord_iterate,matrixWord_comp,Bool.xor_comm,wrap_graph_total]
  have he : (v.symm)^n*(E*(v^n)⁻¹).symm=E.symm := by
    change (v⁻¹)^n*(E*(v^n)⁻¹)⁻¹=E⁻¹
    rw [←inv_pow]
    group
  rw [he,Nat.mul_succ]

end Feit.TypeAMatrixWordReturnR9

import Feit.TypeAPrimeGraphWrapChartsR9
import Feit.SignedPrimeTorusDenominatorR8

/-! WORK ONLY: the literal internal/wrap reference-chart return is the
 original full-F signed permutation. The primal order is wrap after all
 internal arrows; the opposite dual order is reversed with inverse local
 permutations. No commutation of the original E and local v is assumed. -/
noncomputable section
namespace Feit.TypeAReferenceTorusReturnR9
open WeightCentralizerActionPowersR7 TypeAPrimeGraphWrapChartsR9
open SignedPrimeTorusDenominatorR8 TypeAMonomialTorusChartsR9

def graphSign (b : Bool) : ℤ := if b then -1 else 1

theorem graphSign_xor (a b : Bool) :
    graphSign (Bool.xor a b)=graphSign a*graphSign b := by
  cases a <;> cases b <;> rfl

theorem graphSign_square (b : Bool) : graphSign b*graphSign b=1 := by
  cases b <;> norm_num [graphSign]

theorem graphSign_powerGraph (b : Bool) (n : ℕ) :
    graphSign (powerGraph b n)=(graphSign b)^n := by
  cases b
  · simp [powerGraph,graphSign]
  · rcases Nat.even_or_odd n with hn|hn
    · rw [powerGraph_even true n hn]
      obtain ⟨a,rfl⟩ := hn
      norm_num [graphSign,←two_mul,pow_mul]
    · rw [powerGraph_odd true n hn]
      obtain ⟨a,rfl⟩ := hn
      norm_num [graphSign,pow_add,pow_mul]

theorem graphSign_wrap (n : ℕ) (b epsilon : Bool) :
    graphSign (wrapGraph (n+1) b epsilon)*(graphSign b)^n=graphSign epsilon := by
  rw [wrapGraph,graphSign_xor,defectGraph,graphSign_xor,graphSign_powerGraph]
  calc
    _=(graphSign b*graphSign b)^(n+1)*graphSign epsilon := by
      rw [mul_pow]
      simp only [pow_succ]
      ring
    _=_ := by rw [graphSign_square,one_pow,one_mul]

theorem signedPrimePower_eq_sign (p k : ℕ) (b : Bool) :
    signedPrimePower p k b=graphSign b*(p:ℤ)^k := by
  cases b <;> simp [signedPrimePower,graphSign]

theorem signed_wrap (p k n : ℕ) (b epsilon : Bool) :
    signedPrimePower p k (wrapGraph (n+1) b epsilon)*(signedPrimePower p k b)^n=
      signedPrimePower p (k*(n+1)) epsilon := by
  simp only [signedPrimePower_eq_sign,mul_pow]
  calc
    _=(graphSign (wrapGraph (n+1) b epsilon)*(graphSign b)^n)*
        ((p:ℤ)^k*((p:ℤ)^k)^n) := by ring
    _=graphSign epsilon*(p:ℤ)^(k*(n+1)) := by
      rw [graphSign_wrap,←pow_succ',←pow_mul]

section Tuple
variable (I T : Type*) [CommGroup T]

def tupleAction (e : Equiv.Perm I) (q : ℤ) (t : I → T) : I → T :=
  fun i=>t (e.symm i)^q

theorem tupleAction_comp (e f : Equiv.Perm I) (q r : ℤ) (t : I → T) :
    tupleAction I T e q (tupleAction I T f r t)=tupleAction I T (e*f) (q*r) t := by
  funext i
  change (t (f.symm (e.symm i))^r)^q=t (f.symm (e.symm i))^(q*r)
  rw [←zpow_mul,Int.mul_comm r q]

theorem tupleAction_iterate (v : Equiv.Perm I) (q : ℤ) (n : ℕ) (t : I → T) :
    (tupleAction I T v q)^[n] t=tupleAction I T (v^n) (q^n) t := by
  induction n with
  | zero =>
    funext i
    simp [tupleAction,Equiv.Perm.one_def]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,tupleAction_comp,pow_succ',pow_succ']

theorem primal_tuple_return (p k n : ℕ) (b epsilon : Bool)
    (v E : Equiv.Perm I) (t : I → T) :
    tupleAction I T (E*(v^n)⁻¹) (signedPrimePower p k (wrapGraph (n+1) b epsilon))
      ((tupleAction I T v (signedPrimePower p k b))^[n] t)=
    tupleAction I T E (signedPrimePower p (k*(n+1)) epsilon) t := by
  rw [tupleAction_iterate,tupleAction_comp,signed_wrap]
  have he : (E*(v^n)⁻¹)*(v^n)=E := by group
  rw [he]

theorem dual_tuple_return (p k n : ℕ) (b epsilon : Bool)
    (v E : Equiv.Perm I) (t : I → T) :
    (tupleAction I T v.symm (signedPrimePower p k b))^[n]
      (tupleAction I T (E*(v^n)⁻¹).symm
        (signedPrimePower p k (wrapGraph (n+1) b epsilon)) t)=
    tupleAction I T E.symm (signedPrimePower p (k*(n+1)) epsilon) t := by
  rw [tupleAction_iterate,tupleAction_comp]
  have he : (v.symm)^n*(E*(v^n)⁻¹).symm=E.symm := by
    change (v⁻¹)^n*(E*(v^n)⁻¹)⁻¹=E⁻¹
    rw [←inv_pow]
    group
  rw [he,Int.mul_comm ((signedPrimePower p k b)^n),signed_wrap]

end Tuple

section Polynomial
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (A : Type) [CommRing A] [Algebra L A]

theorem polynomial_tupleAction (k : ℕ) (b : Bool) (e : Equiv.Perm I) (t : I → Aˣ) :
    diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b e t=
      tupleAction I Aˣ e (signedPrimePower p k b) t := by
  funext i
  change unitOperation A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b
    (t (e.symm i))=(t (e.symm i))^(signedPrimePower p k b)
  rw [TypeAMonomialTorusBaseChangeR9.unitOperation_scalarPower]
  cases b <;> simp [signedPrimePower,Nat.cast_pow]

theorem primal_reference_return (k n : ℕ) (b epsilon : Bool)
    (v E : Equiv.Perm I) (t : I → Aˣ) :
    diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A)
      (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹)
      ((diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b v)^[n] t)=
    diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p (k*(n+1)) A)
      epsilon E t := by
  have hlocal : diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b v=
      tupleAction I Aˣ v (signedPrimePower p k b) := by
    funext u
    exact polynomial_tupleAction L I p A k b v u
  rw [hlocal,polynomial_tupleAction,polynomial_tupleAction]
  exact primal_tuple_return I Aˣ p k n b epsilon v E t

theorem dual_reference_return (k n : ℕ) (b epsilon : Bool)
    (v E : Equiv.Perm I) (t : I → Aˣ) :
    (diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b v.symm)^[n]
      (diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A)
        (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹).symm t)=
    diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p (k*(n+1)) A)
      epsilon E.symm t := by
  have hlocal : diagonalAction I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b v.symm=
      tupleAction I Aˣ v.symm (signedPrimePower p k b) := by
    funext u
    exact polynomial_tupleAction L I p A k b v.symm u
  rw [hlocal,polynomial_tupleAction,polynomial_tupleAction]
  exact dual_tuple_return I Aˣ p k n b epsilon v E t

end Polynomial
end Feit.TypeAReferenceTorusReturnR9

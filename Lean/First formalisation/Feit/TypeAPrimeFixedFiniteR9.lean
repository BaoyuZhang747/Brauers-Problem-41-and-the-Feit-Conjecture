import Feit.ProjectiveMatrixFixedFiniteR7
import Feit.MatrixFrobeniusFiniteFieldR6

/-! Finite fixed groups follow from an actual componentwise positive
Frobenius power. The prime-power GL/PGL targets use the literal finite fixed
subfield in the given algebraic closure. No Lang or supplied finiteness
hypothesis is used for those targets. Polynomial power identities and their
original source binding remain separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAPrimeFixedFiniteR9
open Matrix LangFixedTransporterR3 WeightCentralizerFrobeniusPowerR6
open FiniteFieldFixedMatricesR3 FiniteFrobeniusFixedFieldR6

variable {G : Type*} [Group G]

theorem fixed_power (a : MulAut G) (g : G) (hg : a g=g) (m : ℕ) :
    (a^m) g=g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',MulAut.mul_apply,ih,hg]

/-- Inject the actual product fixed subgroup into the finite component groups. -/
theorem finite_of_component_power (J : Type*) [Finite J]
    (a : MulAut (J → G)) (phi : J → MulAut G) (m : ℕ)
    (hpower : ∀g, (a^m) g=fun j=>phi j (g j))
    [∀j, Finite (fixedSubgroup (phi j))] : Finite (fixedSubgroup a) := by
  let f : fixedSubgroup a → (j : J) → fixedSubgroup (phi j) := fun g j =>
    ⟨g.val j,by
      have hp := congrFun (hpower g.val) j
      have hf := congrArg (fun y : J → G => y j) (fixed_power a g.val g.property m)
      exact hp.symm.trans hf⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  funext j
  exact congrArg Subtype.val (congrFun he j)

variable (P L : Type) [Field P] [Finite P] [Field L] [IsAlgClosed L]
  [Algebra P L] [Algebra.IsAlgebraic P L]
  (I : Type*) [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)

include hP in
theorem generalLinear_prime_fixed_finite (t : ℕ) (ht : 0<t) :
    Finite (fixedSubgroup (ambient I L 1 false (iterateFrobeniusEquiv L p t))) := by
  letI : Finite (field P L t) := finite P L t ht
  letI : Algebra.IsAlgebraic (field P L t) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L t)
  have hc : Nat.card (field P L t)=p^t := by rw [card P L t ht,hP]
  have he := MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate (field P L t) L p t hc
  rw [←he]
  exact ProjectiveMatrixFixedFiniteR7.generalLinear_fixed_finite I L (field P L t) 1 false

include hP in
theorem projective_prime_fixed_finite (t : ℕ) (ht : 0<t) :
    Finite (fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L 1 false
      (iterateFrobeniusEquiv L p t))) := by
  letI : Finite (field P L t) := finite P L t ht
  letI : Algebra.IsAlgebraic (field P L t) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L t)
  have hc : Nat.card (field P L t)=p^t := by rw [card P L t ht,hP]
  have he := MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate (field P L t) L p t hc
  rw [←he]
  exact ProjectiveMatrixFixedFiniteR7.projective_fixed_finite I L (field P L t) 1 false

include hP in
theorem generalLinear_product_fixed_finite (J : Type*) [Finite J]
    (a : MulAut (J → GeneralLinearGroup I L)) (m t : ℕ) (ht : 0<t)
    (hpower : ∀g, (a^m) g=fun j=>ambient I L 1 false (iterateFrobeniusEquiv L p t) (g j)) :
    Finite (fixedSubgroup a) := by
  letI := generalLinear_prime_fixed_finite P L I p hP t ht
  exact finite_of_component_power J a
    (fun _=>ambient I L 1 false (iterateFrobeniusEquiv L p t)) m hpower

include hP in
theorem projective_product_fixed_finite (J : Type*) [Finite J]
    (a : MulAut (J → ProjGenLinGroup I L)) (m t : ℕ) (ht : 0<t)
    (hpower : ∀g, (a^m) g=fun j=>ProjectiveMatrixFrobeniusR7.action I L 1 false
      (iterateFrobeniusEquiv L p t) (g j)) : Finite (fixedSubgroup a) := by
  letI := projective_prime_fixed_finite P L I p hP t ht
  exact finite_of_component_power J a
    (fun _=>ProjectiveMatrixFrobeniusR7.action I L 1 false (iterateFrobeniusEquiv L p t)) m hpower

end Feit.TypeAPrimeFixedFiniteR9

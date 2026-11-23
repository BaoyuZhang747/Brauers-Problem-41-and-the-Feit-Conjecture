import Feit.TypeAPrimeFixedFiniteR9
import Feit.SpecialLinearPolynomialActionsR8

/-! Literal polynomial iterate guards imply finite point fixed groups.
The projective calculation descends each iterate through componentwise
GL-to-PGL projection; it requires no fixed lift for the whole cyclic word.
These are local implication lemmas, not new source or published inputs. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAPolynomialFixedFiniteR9
open Matrix LangFixedTransporterR3 WeightCentralizerFrobeniusPowerR6
open FiniteFieldFixedMatricesR3

variable {X Y : Type*} (q : X → Y) (a : Y → Y) (u : X → X)

theorem iterate_on_lift (h : ∀g, a (q g)=q (u g)) (m : ℕ) (g : X) :
    a^[m] (q g)=q (u^[m] g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h]

variable {G : Type*} [Group G]

theorem power_apply (a : MulAut G) (m : ℕ) (g : G) :
    (a^m) g=(a : G → G)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',MulAut.mul_apply,Function.iterate_succ_apply',ih]

variable (L : Type) [Field L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem pure_action_polynomial (t : ℕ) (g : GeneralLinearGroup I L) :
    ambient I L 1 false (iterateFrobeniusEquiv L p t) g=
      GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p t L) g := by
  apply Units.ext
  ext i j
  rfl

variable (P : Type) [Field P] [Finite P] [Algebra P L] [Algebra.IsAlgebraic P L]
  (hP : Nat.card P=p) (J : Type*) [Finite J]

include hP in
theorem primal_finite (a : MulAut (J → GeneralLinearGroup I L))
    (u : (J → GeneralLinearGroup I L) → (J → GeneralLinearGroup I L))
    (hsquare : ∀g, a g=u g) (m t : ℕ) (ht : 0<t)
    (hpoly : ∀g, u^[m] g=fun j=>GeneralLinearGroup.map
      (SpecialLinearPolynomialActionsR8.scalarPower L p t L) (g j)) :
    Finite (fixedSubgroup a) := by
  apply TypeAPrimeFixedFiniteR9.generalLinear_product_fixed_finite P L I p hP J a m t ht
  intro g
  rw [power_apply]
  have ha : (a : (J → GeneralLinearGroup I L) → (J → GeneralLinearGroup I L))=u := funext hsquare
  rw [ha,hpoly]
  funext j
  exact (pure_action_polynomial L I p t (g j)).symm

include hP in
theorem dual_finite (a : MulAut (J → ProjGenLinGroup I L))
    (u : (J → GeneralLinearGroup I L) → (J → GeneralLinearGroup I L))
    (hsquare : ∀g, a (fun j=>ProjGenLinGroup.mk (g j))=fun j=>ProjGenLinGroup.mk (u g j))
    (m t : ℕ) (ht : 0<t)
    (hpoly : ∀g, u^[m] g=fun j=>GeneralLinearGroup.map
      (SpecialLinearPolynomialActionsR8.scalarPower L p t L) (g j)) :
    Finite (fixedSubgroup a) := by
  apply TypeAPrimeFixedFiniteR9.projective_product_fixed_finite P L I p hP J a m t ht
  intro z
  choose g hg using fun j=>ProjGenLinGroup.mk_surjective (z j)
  have hz : (fun j=>ProjGenLinGroup.mk (g j))=z := funext hg
  rw [←hz,power_apply]
  have h := iterate_on_lift (fun v : J → GeneralLinearGroup I L=>fun j=>ProjGenLinGroup.mk (v j))
    (a : (J → ProjGenLinGroup I L) → (J → ProjGenLinGroup I L)) u hsquare m g
  rw [h,hpoly]
  funext j
  rw [ProjectiveMatrixFrobeniusR7.action_mk,pure_action_polynomial]

end Feit.TypeAPolynomialFixedFiniteR9

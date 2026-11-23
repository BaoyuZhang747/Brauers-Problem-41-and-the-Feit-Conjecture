import Feit.ScalarLabelAffineOrbitActionR6
import Feit.MatrixPrimeFrobeniusR6

/-! The literal unit p-power actions are powers of ONE actual prime
Frobenius, and the affine inverse action is the original graph index map.
These are coordinate equalities for the simultaneous-reflection consumer. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelPrimeUnitActionsR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAffineOrbitActionR6

variable (L : Type*) [Field L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]

def primeAction : MulAut Lˣ := Units.mapEquiv (iterateFrobeniusEquiv L p 1).toMulEquiv

theorem primeAction_power (k : ℕ) :
    (primeAction L p)^k=Units.mapEquiv (iterateFrobeniusEquiv L p k).toMulEquiv := by
  induction k with
  | zero =>
    apply MulEquiv.ext
    intro x
    apply Units.ext
    change (x:L)=(x:L)^(p^0)
    rw [pow_zero,pow_one]
  | succ k ih =>
    rw [pow_succ',ih]
    apply MulEquiv.ext
    intro x
    apply Units.ext
    change ((x:L)^(p^k))^(p^1)=(x:L)^(p^(k+1))
    rw [←pow_mul,←pow_add]

omit [IsAlgClosed L] in
 theorem graph_index_eq (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]
    (lam : ScalarLabels L phi d n) (c : Lˣ)
    (hc : ∀x,weight L phi d n lam (c*x⁻¹)=weight L phi d n lam x) :
    indexAction L phi d n lam (MulEquiv.inv Lˣ) c hc=
      ScalarLabelGraphPermutationR6.permutation L phi d n lam c hc := by
  apply Equiv.ext
  intro i
  have he : (indexAction L phi d n lam (MulEquiv.inv Lˣ) c hc i).1=
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam c hc i).1 := Subtype.ext rfl
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus phi d => weight L phi d n lam x.val) he)).mpr rfl

end Feit.ScalarLabelPrimeUnitActionsR7

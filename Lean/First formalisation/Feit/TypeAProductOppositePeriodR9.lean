import Feit.TypeAProductPeriodR9

/-! The actual opposite product cocharacter word has the SAME scalar
period as the primal word. The proof uses the already derived perfect
product pairing; no new nondegeneracy or period input is introduced. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductOppositePeriodR9
open TypeADiagonalLatticesR8 TypeAProductRootDatumR8 TypeAProductTorusR8
open TypeAProductPeriodR9
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable (v : Equiv.Perm J) (e : J→Equiv.Perm I) (Q : ℤ)

def oppositeEnd : AddMonoid.End (J→Cocharacter I) :=
  oppositePullback J I v e (fun _=>Q)

theorem power_adjoint (m : ℕ) (x : J→Character I) (y : J→Cocharacter I) :
    productPairing J I (((primalEnd J I v e Q)^m) x) y=
      productPairing J I x (((oppositeEnd J I v e Q)^m) y) := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ]
    change productPairing J I (primalPullback J I v e (fun _=>Q)
      (((primalEnd J I v e Q)^m) x)) y=
        productPairing J I x (((oppositeEnd J I v e Q)^m)
          (oppositePullback J I v e (fun _=>Q) y))
    rw [opposite_adjoint,ih]

theorem opposite_scalar_period (m : ℕ) (hm : (coordinatePermutation J I v e)^m=1) :
    (oppositeEnd J I v e Q)^m=Q^m • (1 : AddMonoid.End (J→Cocharacter I)) := by
  apply AddMonoidHom.ext
  intro y
  apply (right_bijective J I).injective
  apply LinearMap.ext
  intro x
  change productPairing J I x (((oppositeEnd J I v e Q)^m) y)=
    productPairing J I x (Q^m • y)
  rw [←power_adjoint,primal_scalar_period J I v e Q m hm]
  change productPairing J I (Q^m • x) y=productPairing J I x (Q^m • y)
  simp only [map_smul,LinearMap.smul_apply]

theorem opposite_order_period :
    (oppositeEnd J I v e Q)^(orderOf (coordinatePermutation J I v e))=
      Q^(orderOf (coordinatePermutation J I v e)) • (1 : AddMonoid.End (J→Cocharacter I)) :=
  opposite_scalar_period J I v e Q _ (pow_orderOf_eq_one _)

end Feit.TypeAProductOppositePeriodR9

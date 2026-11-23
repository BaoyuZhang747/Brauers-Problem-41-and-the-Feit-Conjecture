import Feit.TypeAOrderedFramedOldFixedR10
import Feit.TypeAOrderedDualRadicalsR10
import Mathlib.Algebra.Group.Commute.Hom

/-! WORK ONLY. The actual opposite cyclic dual parameter has components
obtained by inverse field-point arrows from its original coordinate zero.
The existing FULL algebraic point-centralizer hypothesis on that original
parameter therefore controls every arbitrary commuting product tuple.
No commuting tuple is assumed rational or fixed. Inverse Frobenius occurs
only inside automorphisms of algebraically closed field points, never on
schemes or test algebras. No source875, reduced subgroup or BDR claim follows. -/
noncomputable section
namespace Feit.TypeAOrderedDualCentralizerR10
open Matrix LangFixedTransporterR3 ClassicalBlockRationalDLInterfaceR7
open TypeACyclicFixedEquivR10 TypeAOrderedFramedOldFixedR10

private theorem inverse_power_centralizer {G : Type} [Group G]
    (M : Subgroup G) (a : MulAut G)
    (ha : ∀g,g∈M → a.symm g∈M) (s : G)
    (hs : ∀g,Commute g s → g∈M) (n : ℕ)
    (g : G) (hg : Commute g ((a.symm^n) s)) : g∈M := by
  induction n generalizing g with
  | zero => exact hs g (by simpa only [pow_zero,MulAut.one_apply] using hg)
  | succ n ih =>
    have hc : Commute (a g) ((a.symm^n) s) := by
      simpa only [MulEquiv.coe_toMonoidHom,pow_succ',MulAut.mul_apply,MulEquiv.apply_symm_apply] using
        hg.map a.toMonoidHom
    have hm := ha (a g) (ih (a g) hc)
    simpa only [MulEquiv.symm_apply_apply] using hm

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D : BlockDatum F L) (r k : ℕ) (b : Bool) (v : Equiv.Perm (Fin D.n))

/-- The SAME original full geometric-point hypothesis transports along the
actual opposite arrows, with no rational restriction on the commuting tuple. -/
theorem full_product_centralizer (hcard : Nat.card F=p^(k*(r+1)))
    (hv : ∀i j,D.weight (v i)=D.weight (v j) ↔ D.weight i=D.weight j)
    (s : dualGroup F L p D r k b v true)
    (hC : fullAlgebraicCentralizerContained F L D
      (dualEquiv F L p D r k b v hcard hv true s))
    (g : Fin (r+1) → PGL L D.n) (hg : Commute g s.val) :
    g ∈ TypeAOrderedDualRadicalsR10.productLevi (Fin D.n) L (Fin (r+1)) D.weight := by
  have hi : ∀i j,D.weight (v.symm i)=D.weight (v.symm j) ↔ D.weight i=D.weight j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (hv (v.symm i) (v.symm j)).symm
  have hzero : (dualEquiv F L p D r k b v hcard hv true s).val=s.val 0 :=
    dualEquiv_zero F L p D r k b v hcard hv true s
  have hbase : ∀x : PGL L D.n,Commute x (s.val 0) →
      x∈(GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L).map
        ProjGenLinGroup.mk := by
    intro x hx
    apply hC x
    simpa only [hzero] using hx
  have hfixed : leftAut (PGL L D.n) r
      (TypeAOrderedOldFixedR10.internalPGL F L p D k b v)
      (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v) s.val=s.val := by
    rw [←dual_eq_left F L p D r k b v]
    exact s.property.1
  intro j
  have hcoords : s.val j=
      ((TypeAOrderedOldFixedR10.internalPGL F L p D k b v).symm^j.val) (s.val 0) :=
    left_fixed_coordinates (PGL L D.n) r
      (TypeAOrderedOldFixedR10.internalPGL F L p D k b v)
      (TypeAOrderedOldFixedR10.wrapPGL F L p D r k b v) ⟨s.val,hfixed⟩ j
  have hc : Commute (g j) (s.val j) := show g j*s.val j=s.val j*g j from congrFun hg.eq j
  rw [hcoords] at hc
  apply inverse_power_centralizer
    ((GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk)
    (TypeAOrderedOldFixedR10.internalPGL F L p D k b v) ?_ (s.val 0) hbase j.val (g j) hc
  intro x hx
  exact TypeACyclicMatrixRestrictionsR10.dual_inverse_mem (Fin D.n) L D.weight true
    v.symm hi b (iterateFrobeniusEquiv L p k) x hx

end Feit.TypeAOrderedDualCentralizerR10

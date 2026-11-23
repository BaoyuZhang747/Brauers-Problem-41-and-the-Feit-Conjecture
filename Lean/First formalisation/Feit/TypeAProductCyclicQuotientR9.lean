import Feit.TypeAProductCyclicLatticeR9

/-! The actual native product cokernel and return cokernel are integrally
isomorphic through the literal prefix sum. This uses only the proved
operator identity and cyclic elimination, independently of any scalar
period, psi, cardinality, or point parametrization. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductCyclicQuotientR9
open TypeADiagonalLatticesR8 TypeAProductCyclicLatticeR9
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : ℕ→Equiv.Perm I) (Q : ℤ) (r : ℕ)

def nativeCyclicEquiv :
    ((Fin (r+1)→Character I) ⧸ (nativeEnd I e Q r-1).range) ≃+
      CyclicLatticeCokernelR8.cyclicCokernel (Character I)
        (arrows I e Q) (arrows I e Q r) r :=
  QuotientAddGroup.quotientAddEquivOfEq (by rw [nativeEnd_eq_shift]; rfl)

def equivalence :
    ((Fin (r+1)→Character I) ⧸ (nativeEnd I e Q r-1).range) ≃+
      (Character I ⧸ (returnEnd I e Q r-1).range) :=
  (nativeCyclicEquiv I e Q r).trans
    (CyclicLatticeCokernelR8.cokernelEquiv (Character I)
      (arrows I e Q) (arrows I e Q r) r)

theorem equivalence_eq_map (x : (Fin (r+1)→Character I) ⧸ (nativeEnd I e Q r-1).range) :
    equivalence I e Q r x=cokernelMap I e Q r x := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (nativeEnd I e Q r-1).range x
  rfl

theorem cokernelMap_bijective : Function.Bijective (cokernelMap I e Q r) := by
  have h : (fun x=>equivalence I e Q r x)=(cokernelMap I e Q r) :=
    funext (equivalence_eq_map I e Q r)
  rw [←h]
  exact (equivalence I e Q r).bijective

end Feit.TypeAProductCyclicQuotientR9

import Feit.E7OrderSixLattice

/-! The literal affine minuscule symmetry in the order-six lattice calculation.
It acts on the actual C3^2 quotient by interchanging the two residue coordinates. -/

noncomputable section
namespace Feit.E7OrderSixLattice

def symmetry : Lattice →+ Lattice where
  toFun x := ![x 5-2*x 6, x 1-2*x 6, x 4-3*x 6, x 3-4*x 6,
    x 2-3*x 6, x 0-2*x 6, -x 6]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring

theorem symmetry_involutive : Function.Involutive symmetry := by
  intro x
  funext i
  fin_cases i <;> simp [symmetry]

def symmetryEquiv : Lattice ≃+ Lattice :=
  { symmetry with
    invFun := symmetry
    left_inv := symmetry_involutive
    right_inv := symmetry_involutive }

theorem symmetry_central : symmetry centralVector = -centralVector := by decide

def rootPermutation : Equiv.Perm (Fin 6) where
  toFun i := ![5,4,2,3,1,0] i
  invFun i := ![5,4,2,3,1,0] i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

theorem symmetry_root (i : Fin 6) : symmetry (rootVector i) = rootVector (rootPermutation i) := by
  fin_cases i <;> decide

theorem residue_symmetry (x : Lattice) : residue (symmetry x) = (residue x).swap := by
  change (((x 4 - 3*x 6 : ℤ) : ZMod 3), ((x 2 - 3*x 6 : ℤ) : ZMod 3)) =
    ((x 4 : ZMod 3), (x 2 : ZMod 3))
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [show (3 : ZMod 3) = 0 by decide]
  simp

theorem symmetry_mem_total_iff (x : Lattice) : symmetry x ∈ totalLattice ↔ x ∈ totalLattice := by
  rw [totalLattice_eq_kernel]
  change residue (symmetry x) = 0 ↔ residue x = 0
  rw [residue_symmetry]
  exact Prod.swap_inj.symm.trans (by rfl)

def quotientSwap : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) := AddEquiv.prodComm

def quotientSymmetry : Lattice ⧸ totalLattice ≃+ Lattice ⧸ totalLattice :=
  totalQuotientEquiv.trans (quotientSwap.trans totalQuotientEquiv.symm)

theorem totalQuotientEquiv_mk (x : Lattice) :
    totalQuotientEquiv (QuotientAddGroup.mk x) = residue x := rfl

theorem quotientSymmetry_mk (x : Lattice) :
    quotientSymmetry (QuotientAddGroup.mk x) = QuotientAddGroup.mk (symmetry x) := by
  apply totalQuotientEquiv.injective
  simp only [quotientSymmetry, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    totalQuotientEquiv_mk]
  exact (residue_symmetry x).symm

end Feit.E7OrderSixLattice

import Feit.HigherBSingletonOriginalOmegaR55
import Feit.FiniteFieldPowerIndexR3

/-! The actual SO/Omega quotient on the same split-Q coordinate model.
The literal third torus makes the restricted spinor map onto. Taylor's
same-form kernel identity then identifies the quotient with field square
classes; the retained finite-field power index gives its cardinality two.
This is the index-two prerequisite in odd_type_b_quasiisolated.tex420-432.
Spin/Jordan character identification and nontrivial central twisting remain
separate original application data. No restriction irreducibility is assumed
or concluded here. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups
namespace Feit.HigherBSingletonNormalQuotientR56
open Matrix HigherBSingletonSplitOrthogonalR55
open HigherBSingletonOrthogonalFieldModelR55 HigherBSingletonOriginalOmegaR55
open HigherBSingletonNormalSpinorR55 OddOrthogonalSpinorTorusR34

private theorem square_classes_card (k : Type) [Field k] [Finite k]
    (hodd : (2 : k) ≠ 0) : Nat.card (SquareClasses k) = 2 := by
  have hne : (-1 : kˣ) ≠ 1 := by
    intro he
    have hv : (-1 : k) = 1 := congrArg (fun u : kˣ => (u : k)) he
    have hh := congrArg (fun x : k => (1 : k) + x) hv
    apply hodd
    simpa only [add_neg_cancel, ← two_mul, mul_one] using hh.symm
  have ho : orderOf (-1 : kˣ) = 2 := orderOf_eq_prime (by simp) hne
  have hd : 2 ∣ Nat.card k - 1 := by
    have h := orderOf_dvd_natCard (-1 : kˣ)
    rw [ho, Nat.card_units] at h
    exact h
  change (powMonoidHom (α := kˣ) 2).range.index = 2
  rw [FiniteFieldPowerIndexR3.units_power_index]
  exact Nat.gcd_eq_left hd

variable (k : Type) [Field k] [Finite k] (n : ℕ)
  (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]

local instance omegaNormal : (omega k n F).Normal := omega_normal k n F

/-- The existing GL3 block, with codomain its literal normal subgroup. -/
def normalBlock : GL (Fin 3) k →* normal k n F :=
  ((iota k n F).comp ((MonoidHom.id (GL (Fin 3) k)).prod
    (1 : GL (Fin 3) k →* (HigherBSingletonShortRootR54.shortHom (F := k)).range))).codRestrict
      (normal k n F) (fun g => iota_mem_normal k n F _)

variable (theta : orthogonal k n →* SquareClasses k)
  (hreflection : ∀ a, theta (HigherBSingletonThirdPlaneR55.reflection k n a) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
  (hSL3 : Group.IsPerfect (SL(3,k)))

include hreflection hSL3 in
/-- Every square class is realized by the same third-plane torus in D0. -/
theorem normal_spinor_surjective :
    Function.Surjective (spinor k n F theta) := by
  apply OddOrthogonalSpinorTorusR34.spinor_surjective (normalBlock k n F)
  intro g
  exact spinor_iota k n F theta hreflection hSL3 g

variable (hodd : (2 : k) ≠ 0) (hTaylor : TaylorKernelStatement k n theta)

/-- The actual normal/Omega quotient, preserving the given spinor map. -/
def quotientEquiv :
    (normal k n F ⧸ (omega k n F).subgroupOf (normal k n F)) ≃* SquareClasses k :=
  (QuotientGroup.quotientMulEquivOfEq
    (spinor_kernel k n F theta hodd hTaylor).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (spinor k n F theta)
        (normal_spinor_surjective k n F theta hreflection hSL3))

include hreflection hSL3 hodd hTaylor in
/-- The manuscript's index two is derived on the same D0 and Omega. -/
theorem normal_omega_index_two :
    Nat.card (normal k n F ⧸ (omega k n F).subgroupOf (normal k n F)) = 2 := by
  rw [Nat.card_congr (quotientEquiv k n F theta hreflection hSL3 hodd hTaylor).toEquiv]
  exact square_classes_card k hodd

end Feit.HigherBSingletonNormalQuotientR56

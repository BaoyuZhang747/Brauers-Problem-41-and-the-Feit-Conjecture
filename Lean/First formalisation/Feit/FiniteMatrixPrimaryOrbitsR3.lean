import Feit.MatrixPrimaryPartitionR3
import Feit.FiniteMatrixEigenKernelFrobeniusR3
import Feit.FiniteUnitaryEigenKernelProfilesR3

/-! Primary partition labels on genuine scalar Frobenius orbits for actual
finite GL and signed GU matrices. The labels are constructed from their
nilpotent generalized-eigenspace restrictions. This gives no classification
or weighted exhaustion theorem; only the universal nilpotent Jordan-basis
existence input remains explicit. -/

noncomputable section
universe u v w t
namespace Feit.FiniteMatrixPrimaryOrbitsR3
open MatrixPrimaryPartitionR3 NilpotentJordanBasisInputR3
open FiniteFieldFixedMatricesR3

private theorem value_sameCycle {X Y : Type*} (φ : Equiv.Perm X) (f : X → Y)
    (h : ∀ x, f (φ x) = f x) (a b : X) (hab : φ.SameCycle a b) : f b = f a := by
  have hi (x : X) : f (φ.symm x) = f x := by
    simpa only [Equiv.apply_symm_apply] using (h (φ.symm x)).symm
  obtain ⟨z, rfl⟩ := hab
  induction z using Int.induction_on with
  | zero => simp only [zpow_zero, Equiv.Perm.one_apply]
  | succ z ih =>
    rw [add_comm (z : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, h, ih]
  | pred z ih =>
    rw [sub_eq_add_neg, add_comm (-(z : ℤ)) (-1), zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    change f (φ.symm _) = _
    rw [hi, ih]

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

def scalarFrobenius : Lˣ ≃* Lˣ := Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv

abbrev linearOrbits := Quotient (Equiv.Perm.SameCycle.setoid (scalarFrobenius F L).toEquiv)

theorem linear_primary_sameCycle (g : (Matrix I I F)ˣ) (a b : Lˣ)
    (hab : Equiv.Perm.SameCycle (scalarFrobenius F L).toEquiv a b) :
    primaryPartition hJordan (g.val.map (algebraMap F L)) (b : L) =
      primaryPartition hJordan (g.val.map (algebraMap F L)) (a : L) := by
  apply value_sameCycle (scalarFrobenius F L).toEquiv
    (fun c : Lˣ => primaryPartition hJordan (g.val.map (algebraMap F L)) (c : L)) _ a b hab
  intro c
  apply primaryPartition_eq_of_profiles
  intro k
  change MatrixEigenKernelCoefficientsR3.profile (g.val.map (algebraMap F L))
    (qFrobeniusEquiv F L (c : L)) k = _
  rw [qFrobeniusEquiv_apply]
  exact FiniteMatrixEigenKernelFrobeniusR3.profile_frobenius F L g.val (c : L) k

def linearOrbitPartition (g : (Matrix I I F)ˣ) : linearOrbits F L → YoungDiagram :=
  Quotient.lift (fun a : Lˣ => primaryPartition hJordan (g.val.map (algebraMap F L)) (a : L))
    (fun a b hab => (linear_primary_sameCycle F L hJordan g a b hab).symm)

@[simp] theorem linearOrbitPartition_mk (g : (Matrix I I F)ˣ) (a : Lˣ) :
    linearOrbitPartition F L hJordan g (Quotient.mk _ a) =
      primaryPartition hJordan (g.val.map (algebraMap F L)) (a : L) := rfl

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev unitaryOrbits := Quotient (Equiv.Perm.SameCycle.setoid
  (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L).toEquiv)

theorem unitary_primary_sameCycle
    (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) (a b : Lˣ)
    (hab : Equiv.Perm.SameCycle
      (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L).toEquiv a b) :
    primaryPartition hJordan (g.val.val.map e) (b : L) =
      primaryPartition hJordan (g.val.val.map e) (a : L) := by
  apply primaryPartition_eq_of_profiles
  exact FiniteUnitaryEigenKernelProfilesR3.profile_sameCycle F K L hquad e lengths g a b hab

def unitaryOrbitPartition
    (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) :
    unitaryOrbits F L → YoungDiagram :=
  Quotient.lift (fun a : Lˣ => primaryPartition hJordan (g.val.val.map e) (a : L))
    (fun a b hab => (unitary_primary_sameCycle F K L hquad e hJordan lengths g a b hab).symm)

@[simp] theorem unitaryOrbitPartition_mk
    (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) (a : Lˣ) :
    unitaryOrbitPartition F K L hquad e hJordan lengths g (Quotient.mk _ a) =
      primaryPartition hJordan (g.val.val.map e) (a : L) := rfl

end Unitary
end Feit.FiniteMatrixPrimaryOrbitsR3

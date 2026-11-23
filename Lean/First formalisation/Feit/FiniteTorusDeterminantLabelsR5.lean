import Feit.FiniteTorusDeterminantOrbitsR5

/-! Genuine determinant-line twists act on the actual finite dual labels
by inverse pullback. Exact orbit-degree preservation proves preservation of
the weighted total; unit, multiplication and inverse laws are derived.
Concrete split and unitary actions use the established n!-level labels.
No matrix-character covariance or scalar-side label identification is used. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusDeterminantLabelsR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusDeterminantOrbitsR5

section Generic
variable {T : Type*} [CommGroup T] (φ : MulAut T) (d : ℕ)
  (R : Type*) [CommRing R] [IsDomain R] [Finite (fixedTorus φ d)] (n : ℕ)

/-- Inverse pullback on the actual Young-diagram-valued partition function. -/
def forwardLabel (ell : Characters φ 1 R) (lam : Labels φ d R n) : Labels φ d R n := by
  classical
  let e := boundedEquiv φ d R n ell
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => degree φ d R n o * (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree φ d R n (e o) * (lam.val o).card =
        ∑ o, degree φ d R n o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedEquiv_degree]
    _ = n := lam.property

@[simp] theorem forwardLabel_apply (ell : Characters φ 1 R) (lam : Labels φ d R n)
    (o : BoundedDualOrbits φ d R n) :
    (forwardLabel φ d R n ell lam).val o =
      lam.val ((boundedEquiv φ d R n ell).symm o) := rfl

theorem forwardLabel_total (ell : Characters φ 1 R) (lam : Labels φ d R n) :
    ∑ o, degree φ d R n o * ((forwardLabel φ d R n ell lam).val o).card = n :=
  (forwardLabel φ d R n ell lam).property

@[simp] theorem forwardLabel_one (lam : Labels φ d R n) :
    forwardLabel φ d R n 1 lam = lam := by
  apply Subtype.ext
  funext o
  have he : boundedEquiv φ d R n (1 : Characters φ 1 R) = Equiv.refl _ := by
    apply Equiv.ext
    exact boundedEquiv_one φ d R n
  rw [forwardLabel_apply, he]
  rfl

theorem forwardLabel_mul (ell k : Characters φ 1 R) (lam : Labels φ d R n) :
    forwardLabel φ d R n (ell * k) lam =
      forwardLabel φ d R n ell (forwardLabel φ d R n k lam) := by
  apply Subtype.ext
  funext o
  have he : boundedEquiv φ d R n (ell * k) =
      (boundedEquiv φ d R n k).trans (boundedEquiv φ d R n ell) := by
    apply Equiv.ext
    exact boundedEquiv_mul φ d R n ell k
  simp only [forwardLabel_apply, he]
  rfl

@[simp] theorem forwardLabel_inverse (ell : Characters φ 1 R) (lam : Labels φ d R n) :
    forwardLabel φ d R n ell⁻¹ (forwardLabel φ d R n ell lam) = lam := by
  apply Subtype.ext
  funext o
  simp only [forwardLabel_apply]
  rw [← boundedEquiv_symm φ d R n ell]
  exact congrArg lam.val (Equiv.symm_apply_apply (boundedEquiv φ d R n ell) o)

@[simp] theorem forwardLabel_right_inverse (ell : Characters φ 1 R) (lam : Labels φ d R n) :
    forwardLabel φ d R n ell (forwardLabel φ d R n ell⁻¹ lam) = lam := by
  apply Subtype.ext
  funext o
  simp only [forwardLabel_apply]
  rw [← boundedEquiv_symm φ d R n ell]
  exact congrArg lam.val (Equiv.apply_symm_apply (boundedEquiv φ d R n ell) o)

@[instance_reducible] def labelsAction : MulAction (Characters φ 1 R) (Labels φ d R n) where
  smul := forwardLabel φ d R n
  one_smul := forwardLabel_one φ d R n
  mul_smul := forwardLabel_mul φ d R n

def labelsEquiv (ell : Characters φ 1 R) : Equiv.Perm (Labels φ d R n) where
  toFun := forwardLabel φ d R n ell
  invFun := forwardLabel φ d R n ell⁻¹
  left_inv := forwardLabel_inverse φ d R n ell
  right_inv := forwardLabel_right_inverse φ d R n ell

@[simp] theorem labelsEquiv_val (ell : Characters φ 1 R) (lam : Labels φ d R n)
    (o : BoundedDualOrbits φ d R n) :
    (labelsEquiv φ d R n ell lam).val o =
      lam.val ((boundedEquiv φ d R n ell).symm o) := rfl

theorem labelsEquiv_apply (ell : Characters φ 1 R) (lam : Labels φ d R n)
    (o : BoundedDualOrbits φ d R n) :
    (labelsEquiv φ d R n ell lam).val (boundedEquiv φ d R n ell o) = lam.val o := by
  rw [labelsEquiv_val, Equiv.symm_apply_apply]

def labelsActionHom : Characters φ 1 R →* Equiv.Perm (Labels φ d R n) where
  toFun := labelsEquiv φ d R n
  map_one' := by apply Equiv.ext; intro lam; exact forwardLabel_one φ d R n lam
  map_mul' ell k := by apply Equiv.ext; intro lam; exact forwardLabel_mul φ d R n ell k lam

end Generic

section Concrete
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def linearLabels (n : ℕ) (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    Equiv.Perm (LinearLabels F L n) :=
  labelsEquiv (scalarFrobenius F L) (commonLevel n) ℂ n ell

def unitaryLabels (n : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Equiv.Perm (UnitaryLabels F L n) :=
  labelsEquiv (inverseFrobenius F L) (commonLevel n) ℂ n ell

@[instance_reducible] def linearAction (n : ℕ) :
    MulAction (Characters (scalarFrobenius F L) 1 ℂ) (LinearLabels F L n) :=
  labelsAction (scalarFrobenius F L) (commonLevel n) ℂ n

@[instance_reducible] def unitaryAction (n : ℕ) :
    MulAction (Characters (inverseFrobenius F L) 1 ℂ) (UnitaryLabels F L n) :=
  labelsAction (inverseFrobenius F L) (commonLevel n) ℂ n

end Concrete
end Feit.FiniteTorusDeterminantLabelsR5

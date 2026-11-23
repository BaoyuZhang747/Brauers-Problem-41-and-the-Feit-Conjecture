import Feit.FiniteTorusCommonLevelOrbitsR3

/-! Actual partition-valued labels transport along the proved common-level
norm equivalence. Their weighted totals are preserved by its derived degree
identity. In particular n! and every positive multiple give equivalent
finite label types; no label bijection is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusCommonLevelLabelsR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelOrbitsR3

section Scalar
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m M n : ℕ) (hm : 0 < m) (hM : 0 < M) (hdiv : m ∣ M)
  (hcover : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ m)
  [Finite (fixedTorus φ m)] [Finite (fixedTorus φ M)]

def forwardLabel (lam : Labels φ m ℂ n) : Labels φ M ℂ n := by
  classical
  let e := boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => degree φ M ℂ n o * (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree φ M ℂ n (e o) * (lam.val o).card =
        ∑ o, degree φ m ℂ n o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedEquiv_degree]
    _ = n := lam.property

@[simp] theorem forwardLabel_apply (lam : Labels φ m ℂ n)
    (o : BoundedDualOrbits φ M ℂ n) :
    (forwardLabel L φ Q hφ hQ m M n hm hM hdiv hcover lam).val o =
      lam.val ((boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover).symm o) := rfl

def backwardLabel (lam : Labels φ M ℂ n) : Labels φ m ℂ n := by
  classical
  let e := boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
  refine ⟨fun o => lam.val (e o), ?_⟩
  calc
    ∑ o, degree φ m ℂ n o * (lam.val (e o)).card =
        ∑ o, degree φ M ℂ n (e o) * (lam.val (e o)).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedEquiv_degree]
    _ = ∑ o, degree φ M ℂ n o * (lam.val o).card :=
      Equiv.sum_comp e (fun o => degree φ M ℂ n o * (lam.val o).card)
    _ = n := lam.property

@[simp] theorem backwardLabel_apply (lam : Labels φ M ℂ n)
    (o : BoundedDualOrbits φ m ℂ n) :
    (backwardLabel L φ Q hφ hQ m M n hm hM hdiv hcover lam).val o =
      lam.val (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o) := rfl

def labelsEquiv : Labels φ m ℂ n ≃ Labels φ M ℂ n where
  toFun := forwardLabel L φ Q hφ hQ m M n hm hM hdiv hcover
  invFun := backwardLabel L φ Q hφ hQ m M n hm hM hdiv hcover
  left_inv lam := by
    apply Subtype.ext
    funext o
    simp only [backwardLabel_apply, forwardLabel_apply, Equiv.symm_apply_apply]
  right_inv lam := by
    apply Subtype.ext
    funext o
    simp only [forwardLabel_apply, backwardLabel_apply, Equiv.apply_symm_apply]

theorem labelsEquiv_apply (lam : Labels φ m ℂ n) (o : BoundedDualOrbits φ m ℂ n) :
    (labelsEquiv L φ Q hφ hQ m M n hm hM hdiv hcover lam).val
      (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o) = lam.val o := by
  change lam.val ((boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover).symm
    (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o)) = lam.val o
  rw [Equiv.symm_apply_apply]

end Scalar

section Concrete
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
open FiniteDualOrbitPowersR3
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

abbrev LinearLabelsAt (n M : ℕ) (hM : 0 < M) : Type _ :=
  letI : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  Labels (scalarFrobenius F L) M ℂ n

abbrev UnitaryLabelsAt (n M : ℕ) (hM : 0 < M) : Type _ :=
  letI : Finite (fixedTorus (inverseFrobenius F L) M) :=
    (unitary_finite_periodic F L M hM).to_subtype
  Labels (inverseFrobenius F L) M ℂ n

variable (n M : ℕ) (hM : 0 < M) (hdiv : commonLevel n ∣ M)

def linearLabelsEquiv : LinearLabels F L n ≃ LinearLabelsAt F L n M hM := by
  letI : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  exact labelsEquiv L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn)

def unitaryLabelsEquiv : UnitaryLabels F L n ≃ UnitaryLabelsAt F L n M hM := by
  letI : Finite (fixedTorus (inverseFrobenius F L) M) :=
    (unitary_finite_periodic F L M hM).to_subtype
  exact labelsEquiv L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn)

theorem linearLabelsEquiv_apply (lam : LinearLabels F L n) (o : LinearDualOrbits F L n) :
    (linearLabelsEquiv F L n M hM hdiv lam).val (linearEquiv F L n M hM hdiv o) = lam.val o := by
  let : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  exact labelsEquiv_apply _ _ _ _ _ _ _ _ _ _ _ _ lam o

theorem unitaryLabelsEquiv_apply (lam : UnitaryLabels F L n) (o : UnitaryDualOrbits F L n) :
    (unitaryLabelsEquiv F L n M hM hdiv lam).val (unitaryEquiv F L n M hM hdiv o) = lam.val o := by
  let : Finite (fixedTorus (inverseFrobenius F L) M) :=
    (unitary_finite_periodic F L M hM).to_subtype
  exact labelsEquiv_apply _ _ _ _ _ _ _ _ _ _ _ _ lam o

end Concrete
end Feit.FiniteTorusCommonLevelLabelsR3

import Feit.CyclotomicClosureFiniteRootActionR6
import Feit.FiniteTorusCyclotomicLabelsR6

/-! Literal power permutations on actual scalar orbits and their partition
labels. The exponent and pairing covariance are derived in the imported
pointwise theorem. Inverses, orbit degrees, weighted totals and the same-psi
comparison with the actual cyclotomic-closure coefficient action are proved here.
No ambient semisimple-class or manuscript coset/staircase data is supplied. -/

noncomputable section
open scoped BigOperators
namespace Feit.SourceScalarCyclotomicLabelsR6
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open SourceScalarDeterminantBridgeR5 SourceScalarDualOrbitsR5
open FiniteTorusCyclotomicOrbitsR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d)

/-- The same finite-root exponent, with the source pairing parameters retained
in the interface so that scalar and dual label actions share one convention. -/
def exponent (F L : Type*) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (_ψ : SourceFiniteFieldConventionR5.Convention L p)
    (_φ : MulAut Lˣ) (Q : ℤ) (_hφ : ∀ x, _φ x = x ^ Q) (hQ : (Q : L) = 0)
    (d : ℕ) (hd : 0 < d) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℕ :=
  CyclotomicClosureFiniteRootActionR6.exponent (Q ^ d - 1).natAbs
    (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) σ

theorem exponent_lt (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    exponent F L p ψ φ Q hφ hQ d hd σ < (Q ^ d - 1).natAbs :=
  CyclotomicClosureFiniteRootActionR6.exponent_lt _ _ σ

theorem exponent_coprime (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (exponent F L p ψ φ Q hφ hQ d hd σ).Coprime (Q ^ d - 1).natAbs :=
  CyclotomicClosureFiniteRootActionR6.exponent_coprime _ _ σ

section FiniteScalar
variable [Finite (fixedTorus φ d)]

/-- The point map is literally raising the actual scalar to the derived exponent. -/
def scalarPower (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) : fixedTorus φ d :=
  s ^ exponent F L p ψ φ Q hφ hQ d hd σ

theorem pairing_scalarPower (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd (scalarPower F L p ψ φ Q hφ hQ d hd σ s) =
      galoisCharacter φ d σ (dualCharacter F L p ψ φ Q hφ hQ d hd s) :=
  (CyclotomicClosureFiniteRootActionR6.pairing_coefficient_power F L p ψ φ Q hφ hQ d hd σ s).symm

theorem scalarPower_inverse (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) :
    scalarPower F L p ψ φ Q hφ hQ d hd σ.symm
      (scalarPower F L p ψ φ Q hφ hQ d hd σ s) = s := by
  apply (dualCharacter F L p ψ φ Q hφ hQ d hd).injective
  rw [pairing_scalarPower, pairing_scalarPower,
    FiniteTorusCyclotomicOrbitsR6.galoisCharacter_inverse]

def scalarPowerPermutation (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : Equiv.Perm (fixedTorus φ d) where
  toFun := scalarPower F L p ψ φ Q hφ hQ d hd σ
  invFun := scalarPower F L p ψ φ Q hφ hQ d hd σ.symm
  left_inv := scalarPower_inverse F L p ψ φ Q hφ hQ d hd σ
  right_inv := scalarPower_inverse F L p ψ φ Q hφ hQ d hd σ.symm

@[simp] theorem scalarPowerPermutation_apply (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) :
    scalarPowerPermutation F L p ψ φ Q hφ hQ d hd σ s =
      s ^ exponent F L p ψ φ Q hφ hQ d hd σ := rfl

theorem scalarPower_frobenius (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) :
    scalarPower F L p ψ φ Q hφ hQ d hd σ (torusAutomorphism φ d s) =
      torusAutomorphism φ d (scalarPower F L p ψ φ Q hφ hQ d hd σ s) :=
  (map_pow (torusAutomorphism φ d) s _).symm

theorem orbitEquiv_power_mk (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) :
    scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd
      (Quotient.mk _ (scalarPower F L p ψ φ Q hφ hQ d hd σ s)) =
      FiniteTorusCyclotomicOrbitsR6.orbitMap φ d σ
        (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd (Quotient.mk _ s)) := by
  change Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ d hd
    (scalarPower F L p ψ φ Q hφ hQ d hd σ s)) =
    Quotient.mk _ (galoisCharacter φ d σ (dualCharacter F L p ψ φ Q hφ hQ d hd s))
  rw [pairing_scalarPower]

theorem scalarPower_sameCycle (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) {s t : fixedTorus φ d}
    (hst : Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv s t) :
    Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv
      (scalarPower F L p ψ φ Q hφ hQ d hd σ s)
      (scalarPower F L p ψ φ Q hφ hQ d hd σ t) := by
  apply Quotient.exact (s := Equiv.Perm.SameCycle.setoid (torusAutomorphism φ d).toEquiv)
  apply (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd).injective
  rw [orbitEquiv_power_mk, orbitEquiv_power_mk]
  exact congrArg (fun o => FiniteTorusCyclotomicOrbitsR6.orbitMap φ d σ
    (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o)) (Quotient.sound hst)

def scalarOrbitPower (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Orbits (torusAutomorphism φ d).toEquiv → Orbits (torusAutomorphism φ d).toEquiv :=
  Quotient.map (scalarPower F L p ψ φ Q hφ hQ d hd σ)
    (fun _ _ h => scalarPower_sameCycle F L p ψ φ Q hφ hQ d hd σ h)

@[simp] theorem scalarOrbitPower_mk (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (s : fixedTorus φ d) :
    scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ (Quotient.mk _ s) =
      Quotient.mk _ (scalarPower F L p ψ φ Q hφ hQ d hd σ s) := rfl

theorem orbitEquiv_power (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (o : Orbits (torusAutomorphism φ d).toEquiv) :
    scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd
      (scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o) =
      FiniteTorusCyclotomicOrbitsR6.orbitMap φ d σ (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o) := by
  induction o using Quotient.inductionOn with
  | h s => exact orbitEquiv_power_mk F L p ψ φ Q hφ hQ d hd σ s

theorem scalarOrbitPower_degree (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (o : Orbits (torusAutomorphism φ d).toEquiv) :
    orbitDegree (torusAutomorphism φ d).toEquiv (scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o) =
      orbitDegree (torusAutomorphism φ d).toEquiv o := by
  rw [← scalarOrbitEquiv_degree F L p ψ φ Q hφ hQ d hd, orbitEquiv_power,
    FiniteTorusCyclotomicOrbitsR6.orbitMap_degree, scalarOrbitEquiv_degree]

def scalarOrbitPermutation (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : Equiv.Perm (Orbits (torusAutomorphism φ d).toEquiv) where
  toFun := scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ
  invFun := scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ.symm
  left_inv o := by
    induction o using Quotient.inductionOn with
    | h s => simp only [scalarOrbitPower_mk, scalarPower_inverse]
  right_inv o := by
    induction o using Quotient.inductionOn with
    | h s =>
      simpa only [scalarOrbitPower_mk, AlgEquiv.symm_symm] using
        congrArg (Quotient.mk _) (scalarPower_inverse F L p ψ φ Q hφ hQ d hd σ.symm s)

def boundedScalarPermutation (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Equiv.Perm (BoundedOrbits (torusAutomorphism φ d).toEquiv n) :=
  (scalarOrbitPermutation F L p ψ φ Q hφ hQ d hd σ).subtypeEquiv (by
    intro o
    change (0 < orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o ≤ n) ↔
      (0 < orbitDegree (torusAutomorphism φ d).toEquiv
        (scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o) ∧
      orbitDegree (torusAutomorphism φ d).toEquiv
        (scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o) ≤ n)
    rw [scalarOrbitPower_degree])

theorem boundedScalarPermutation_degree (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    degree (torusAutomorphism φ d).toEquiv
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n σ o) =
      degree (torusAutomorphism φ d).toEquiv o :=
  scalarOrbitPower_degree F L p ψ φ Q hφ hQ d hd σ o.val

theorem boundedOrbitEquiv_power (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n σ o) =
      FiniteTorusCyclotomicOrbitsR6.boundedEquiv φ d n σ
        (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o) := by
  apply Subtype.ext
  exact orbitEquiv_power F L p ψ φ Q hφ hQ d hd σ o.val

section Labels
local instance scalarBounded_finite (n : ℕ) :
    Finite (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := by
  have : Finite (Orbits (torusAutomorphism φ d).toEquiv) := inferInstance
  exact Finite.of_injective Subtype.val Subtype.val_injective
local instance scalarBounded_fintype (n : ℕ) :
    Fintype (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := Fintype.ofFinite _

def scalarLabelPower (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : ScalarLabels L φ d n) :
    ScalarLabels L φ d n := by
  classical
  let e := boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n σ
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => degree (torusAutomorphism φ d).toEquiv o *
    (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree (torusAutomorphism φ d).toEquiv (e o) * (lam.val o).card =
        ∑ o, degree (torusAutomorphism φ d).toEquiv o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedScalarPermutation_degree]
    _ = n := lam.property

theorem scalarLabelPower_apply (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : ScalarLabels L φ d n) (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    (scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam).val
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n σ o) = lam.val o :=
  congrArg lam.val (Equiv.symm_apply_apply
    (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n σ) o)

theorem labelsEquiv_power (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : ScalarLabels L φ d n) :
    labelsEquiv F L p ψ φ Q hφ hQ d hd n (scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam) =
      FiniteTorusCyclotomicLabelsR6.labelsEquiv φ d n σ (labelsEquiv F L p ψ φ Q hφ hQ d hd n lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨a, rfl⟩ := ((boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n σ).trans
    (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n)).surjective o
  simp only [Equiv.trans_apply]
  rw [labelsEquiv_apply, scalarLabelPower_apply, boundedOrbitEquiv_power,
    FiniteTorusCyclotomicLabelsR6.labelsEquiv_apply, labelsEquiv_apply]
end Labels
end FiniteScalar

section Actual
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
omit φ Q hφ hQ d hd in
def linearScalarPower (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : LinearScalarLabels F L n → LinearScalarLabels F L n :=
  scalarLabelPower F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n σ

omit φ Q hφ hQ d hd in
def unitaryScalarPower (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : UnitaryScalarLabels F L n → UnitaryScalarLabels F L n :=
  scalarLabelPower F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n σ

omit φ Q hφ hQ d hd in
theorem linearLabelsEquiv_power (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : LinearScalarLabels F L n) :
    linearLabelsEquiv F L p ψ n (linearScalarPower F L p ψ n σ lam) =
      FiniteTorusCyclotomicLabelsR6.linearLabels F L n σ (linearLabelsEquiv F L p ψ n lam) :=
  labelsEquiv_power F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n σ lam

omit φ Q hφ hQ d hd in
theorem unitaryLabelsEquiv_power (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : UnitaryScalarLabels F L n) :
    unitaryLabelsEquiv F L p ψ n (unitaryScalarPower F L p ψ n σ lam) =
      FiniteTorusCyclotomicLabelsR6.unitaryLabels F L n σ (unitaryLabelsEquiv F L p ψ n lam) :=
  labelsEquiv_power F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n σ lam
end Actual

end Feit.SourceScalarCyclotomicLabelsR6

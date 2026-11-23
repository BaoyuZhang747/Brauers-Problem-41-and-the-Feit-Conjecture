import Feit.OrdinarySourceGradedImagesR6
import Feit.CenteredUnitaryDeterminantSurjectiveR6

/-! The actual determinant-kernel classes in the orbit of each source's
integer-graded Jordan datum have cardinal gcd(k,q-eps). Actual ambient
determinant surjectivity and actual stabilizer images are proved dependencies.
No algebraic orbit, Lang theorem, pair inertia or selection count is assumed.
The passage from these graded-data classes to U1/eta classes is separate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.OrdinarySourceGradedOrbitsR6
open CenteredJordanSumR2 CenteredUnitaryDatumCorrectionR3
open CenteredCentralizerDeterminantR3 CenteredUnitaryAmbientDeterminantR3
open CenteredUnipotentCharacterValuesR2 CenteredUnitaryFiltrationR2
open KernelOrbitStabilizerQuotientR3 OrdinarySourceGradedImagesR6

section Linear
variable (K : Type*) [Field K] [Finite K] {S : Type*} [Fintype S] [DecidableEq S]

abbrev linearClasses (lengths : S → ℕ) :=
  MulAction.orbitRel.Quotient (unitDet (K := K) lengths).ker
    (MulAction.orbit (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths))

theorem linear_uniform_classes_card (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    Nat.card (linearClasses K (uniformLengths k a)) = Nat.gcd k (Nat.card K - 1) := by
  letI : Nonempty (Index (uniformLengths k a)) :=
    ⟨⟨⟨0, ha⟩, ⟨0, CenteredCentralizerIndexR3.staircase_positive k a hk ⟨0, ha⟩⟩⟩⟩
  have hs : Function.Surjective (unitDet (K := K) (uniformLengths k a)) :=
    Matrix.GeneralLinearGroup.det_surjective
  exact (card_kernelOrbits_eq_index (unitDet (K := K) (uniformLengths k a))
    (sourceDatum K (uniformLengths k a)) hs).trans (linear_uniform_index K k a hk ha)

theorem linear_unequal_classes_card (k a b : ℕ) (hk : 0 < k) (hab : b < a) :
    Nat.card (linearClasses K (OrdinaryUnequalLengthsR6.lengths k a b)) =
      Nat.gcd k (Nat.card K - 1) := by
  let s₀ : Fin a := ⟨0, by omega⟩
  letI : Nonempty (Index (OrdinaryUnequalLengthsR6.lengths k a b)) :=
    ⟨⟨s₀, ⟨0, OrdinaryUnequalLengthsR6.lengths_pos k a b hk s₀⟩⟩⟩
  have hs : Function.Surjective (unitDet (K := K) (OrdinaryUnequalLengthsR6.lengths k a b)) :=
    Matrix.GeneralLinearGroup.det_surjective
  exact (card_kernelOrbits_eq_index (unitDet (K := K) (OrdinaryUnequalLengthsR6.lengths k a b))
    (sourceDatum K (OrdinaryUnequalLengthsR6.lengths k a b)) hs).trans
      (linear_unequal_index K k a b hk hab)

end Linear

section Unitary
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S]

abbrev unitaryClasses (lengths : S → ℕ) :=
  MulAction.orbitRel.Quotient (ambientDet F K hquad lengths).ker
    (MulAction.orbit (unitarySubgroup F K hquad lengths) (sourceDatum K lengths))

theorem unitary_uniform_classes_card (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    Nat.card (unitaryClasses F K hquad (uniformLengths k a)) =
      Nat.gcd k (Nat.card F + 1) := by
  have hsize : 0 < ∑ i, uniformLengths k a i := by
    exact Finset.sum_pos' (fun i _ => Nat.zero_le _)
      ⟨⟨0, ha⟩, Finset.mem_univ _, CenteredCentralizerIndexR3.staircase_positive k a hk ⟨0, ha⟩⟩
  have hs := CenteredUnitaryDeterminantSurjectiveR6.ambientDet_surjective F K hquad
    (uniformLengths k a) hsize
  exact (card_kernelOrbits_eq_index (ambientDet F K hquad (uniformLengths k a))
    (sourceDatum K (uniformLengths k a)) hs).trans (unitary_uniform_index F K hquad k a hk ha)

theorem unitary_unequal_classes_card (k a b : ℕ) (hk : 0 < k) (hab : b < a) :
    Nat.card (unitaryClasses F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) =
      Nat.gcd k (Nat.card F + 1) := by
  let s₀ : Fin a := ⟨0, by omega⟩
  have hsize : 0 < ∑ i, OrdinaryUnequalLengthsR6.lengths k a b i := by
    exact Finset.sum_pos' (fun i _ => Nat.zero_le _)
      ⟨s₀, Finset.mem_univ _, OrdinaryUnequalLengthsR6.lengths_pos k a b hk s₀⟩
  have hs := CenteredUnitaryDeterminantSurjectiveR6.ambientDet_surjective F K hquad
    (OrdinaryUnequalLengthsR6.lengths k a b) hsize
  exact (card_kernelOrbits_eq_index (ambientDet F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
    (sourceDatum K (OrdinaryUnequalLengthsR6.lengths k a b)) hs).trans
      (unitary_unequal_index F K hquad k a b hk hab)

end Unitary
end Feit.OrdinarySourceGradedOrbitsR6

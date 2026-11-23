import Feit.FiniteCycleRepeatedSumR8
import Feit.GeometricSourceScalarProfileLabelsR7
import Feit.GeometricSourceProfileCycleCoordinatesR7

/-! The original profile dual tuple traverses each SAME-psi scalar orbit
with exactly its original partition multiplicity. Cycle types change the
enumeration, not the underlying spectral multiplicities. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceProfileMultiplicityR8
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open GeometricSourceProfileCycleCoordinatesR7 SourceScalarDualOrbitsR5
open PartitionJordanStringsR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
local instance torusFintype : Fintype (fixedTorus φ m) := Fintype.ofFinite _

def pointTuple (mu : Labels φ m ℂ n) (i : Fin n) : fixedTorus φ m :=
  let z := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm i
  (torusAutomorphism φ m).symm^[z.2.val]
    (commonScalar F L p ψ φ Q hφ hQ hpower m hm n z.1.1)

theorem pointTuple_index (mu : Labels φ m ℂ n) (c : Cycle φ m n mu)
    (j : Fin (cycleDegree φ m n mu c)) :
    pointTuple F L p ψ φ Q hφ hQ hpower m hm n mu
      (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu ⟨c,j⟩) =
    (torusAutomorphism φ m).symm^[j.val]
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n c.1) := by
  exact congrArg (fun z : GeometricSourceProfileCycleCoordinatesR7.Index φ m n mu =>
    (torusAutomorphism φ m).symm^[z.2.val]
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n z.1.1))
    ((GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm_apply_apply ⟨c, j⟩)

theorem pointTuple_value (mu : Labels φ m ℂ n) (i : Fin n) :
    (pointTuple F L p ψ φ Q hφ hQ hpower m hm n mu i).val =
      dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i := by
  obtain ⟨⟨c,j⟩,rfl⟩ := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).surjective i
  rw [pointTuple_index, dualTuple_index]
  have hv (k : ℕ) (x : fixedTorus φ m) :
      ((torusAutomorphism φ m).symm^[k] x).val = φ.symm^[k] x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [iterate_succ_apply']
      exact congrArg φ.symm ih
  exact hv j.val _

theorem commonScalar_inverse_period (o : BoundedDualOrbits φ m ℂ n) :
    minimalPeriod (⇑(((torusAutomorphism φ m).toEquiv)⁻¹ : Equiv.Perm (fixedTorus φ m)))
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) =
        FiniteTorusDualLabelsR3.degree φ m ℂ n o := by
  let v : Equiv.Perm (fixedTorus φ m) := (torusAutomorphism φ m).toEquiv
  let x := commonScalar F L p ψ φ Q hφ hQ hpower m hm n o
  have he : {y : fixedTorus φ m // Equiv.Perm.SameCycle v⁻¹ x y} ≃
      {y : fixedTorus φ m // Equiv.Perm.SameCycle v x y} :=
    Equiv.subtypeEquivRight (fun _ => Equiv.Perm.sameCycle_inv)
  calc
    _ = Nat.card {y : fixedTorus φ m // Equiv.Perm.SameCycle v⁻¹ x y} :=
      (PermutationSquareCycleGeometryR6.cycle_card v⁻¹ x).symm
    _ = Nat.card {y : fixedTorus φ m // Equiv.Perm.SameCycle v x y} := Nat.card_congr he
    _ = minimalPeriod v x := PermutationSquareCycleGeometryR6.cycle_card v x
    _ = _ := commonScalar_period F L p ψ φ Q hφ hQ hpower m hm n o

theorem cycle_sum (mu : Labels φ m ℂ n) (c : Cycle φ m n mu)
    (f : fixedTorus φ m → ℕ) :
    (∑ j : Fin (cycleDegree φ m n mu c),
      f ((torusAutomorphism φ m).symm^[j.val]
        (commonScalar F L p ψ φ Q hφ hQ hpower m hm n c.1))) =
      cycleLength φ m n mu c *
        ∑ y : {y : fixedTorus φ m // Equiv.Perm.SameCycle (torusAutomorphism φ m).toEquiv
          (commonScalar F L p ψ φ Q hφ hQ hpower m hm n c.1) y}, f y.val := by
  letI : DecidablePred (Equiv.Perm.SameCycle
      (((torusAutomorphism φ m).toEquiv)⁻¹ : Equiv.Perm (fixedTorus φ m))
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n c.1)) :=
    fun _ => Classical.propDecidable _
  have h := FiniteCycleRepeatedSumR8.sum_repeated
    ((torusAutomorphism φ m).toEquiv)⁻¹
    (commonScalar F L p ψ φ Q hφ hQ hpower m hm n c.1)
    (cycleLength φ m n mu c) f
  rw [commonScalar_inverse_period] at h
  refine h.trans (congrArg (fun z : ℕ => cycleLength φ m n mu c * z) ?_)
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight (fun _ => Equiv.Perm.sameCycle_inv)) _ _ (fun _ => rfl)

theorem tuple_sum (mu : Labels φ m ℂ n) (f : fixedTorus φ m → ℕ) :
    (∑ i : Fin n, f (pointTuple F L p ψ φ Q hφ hQ hpower m hm n mu i)) =
      ∑ o : BoundedDualOrbits φ m ℂ n, (mu.val o).card *
        ∑ y : {y : fixedTorus φ m // Equiv.Perm.SameCycle (torusAutomorphism φ m).toEquiv
          (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) y}, f y.val := by
  rw [← Equiv.sum_comp (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu)]
  simp only [Fintype.sum_sigma, pointTuple_index, cycle_sum]
  apply Finset.sum_congr rfl
  intro o _
  let S : ℕ := ∑ y : {y : fixedTorus φ m // Equiv.Perm.SameCycle
    (torusAutomorphism φ m).toEquiv
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) y}, f y.val
  change (∑ j, lengths (mu.val o) j * S) = (mu.val o).card * S
  calc
    _ = (∑ j, lengths (mu.val o) j) * S := (Finset.sum_mul _ _ S).symm
    _ = _ := congrArg (fun z : ℕ => z * S) (sum_lengths (mu.val o))

theorem profile_sum (alpha : ScalarLabels L φ m n)
    (gamma : Profile φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha))
    (f : fixedTorus φ m → ℕ) :
    (∑ i : Fin n, f (pointTuple F L p ψ φ Q hφ hQ hpower m hm n
      (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma) i)) =
      ∑ o : BoundedDualOrbits φ m ℂ n,
        ((labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha).val o).card *
        ∑ y : {y : fixedTorus φ m // Equiv.Perm.SameCycle (torusAutomorphism φ m).toEquiv
          (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) y}, f y.val := by
  rw [tuple_sum]
  simp only [profileLabel_card]

end Feit.GeometricSourceProfileMultiplicityR8

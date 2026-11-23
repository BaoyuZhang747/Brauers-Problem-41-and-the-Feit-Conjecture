import Feit.MatrixPermutationConjugationR3
import Feit.CenteredStandardFieldCorrectionR3

/-! Explicit comparison between two actual standard coordinate systems.
The intervening row equivalence is a permutation, and different chosen
isometries contribute their actual ratio. No naturality of those choices
is asserted. -/

noncomputable section
namespace Feit.StandardMatrixReindexConjugationR3
open HermitianIsometryGroupEquivR3 MatrixPermutationConjugationR3
open CenteredUnitaryCorrectedGroupsR3 FiniteUnitaryFixedMatricesR3
open MatrixGraphFrobeniusR3
open CenteredUnitarySemilinearPairsR3

variable (K : Type*) [Field K]
    {I J n : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype n] [DecidableEq n]
    (b : I ≃ n) (b' : J ≃ n) (e : J ≃ I)

def coordinatePermutation : Equiv.Perm n := b'.symm.trans (e.trans b)

theorem coordinates (u : (Matrix J J K)ˣ) :
    unitReindex b (unitReindex e u) =
      permutationUnit K (coordinatePermutation b b' e) * unitReindex b' u *
        (permutationUnit K (coordinatePermutation b b' e))⁻¹ := by
  rw [← reindex_units_eq_conjugation]
  apply Units.ext
  ext i j
  simp [unitReindex, Matrix.reindexRingEquiv, Matrix.reindex_apply, coordinatePermutation]

def conjugator (S : (Matrix I I K)ˣ) (S' : (Matrix J J K)ˣ) : (Matrix n n K)ˣ :=
  unitReindex b (S⁻¹ * unitReindex e S') * permutationUnit K (coordinatePermutation b b' e)

theorem conjugator_identity (S : (Matrix I I K)ˣ) (S' u : (Matrix J J K)ˣ) :
    unitReindex b (S⁻¹ * unitReindex e u * S) =
      conjugator K b b' e S S' * unitReindex b' (S'⁻¹ * u * S') *
        (conjugator K b b' e S S')⁻¹ := by
  simp only [conjugator, map_mul, map_inv]
  rw [coordinates K b b' e u, coordinates K b b' e S']
  group

theorem permutation_transpose (σ : K ≃+* K) (c : Equiv.Perm n) :
    transposeUnit σ (permutationUnit K c) = (permutationUnit K c)⁻¹ := by
  apply Units.ext
  ext i j
  change σ ((permutationUnit K c).val j i) = ((permutationUnit K c)⁻¹).val i j
  rw [permutationUnit_apply, permutationUnit_inv_apply]
  have he : c.symm j = i ↔ c i = j := by
    constructor
    · intro h
      rw [← h, c.apply_symm_apply]
    · intro h
      rw [← h, c.symm_apply_apply]
  simp only [he]
  split_ifs <;> simp

theorem reindex_transpose (σ : K ≃+* K) (u : (Matrix I I K)ˣ) :
    transposeUnit σ (unitReindex b u) = unitReindex b (transposeUnit σ u) := by
  apply Units.ext
  ext i j
  rfl

theorem conjugator_unitary (σ : K ≃+* K) (H S : (Matrix I I K)ˣ) (S' : (Matrix J J K)ˣ)
    (hS : transposeUnit σ S * H * S = 1)
    (hS' : transposeUnit σ (unitReindex e S') * H * unitReindex e S' = 1) :
    transposeUnit σ (conjugator K b b' e S S') * conjugator K b b' e S S' = 1 := by
  have hA := CenteredStandardFieldCorrectionR3.standard_ratio_gram σ H S (unitReindex e S') hS hS'
  have hB : unitReindex b (transposeUnit σ (S⁻¹ * unitReindex e S')) *
      unitReindex b (S⁻¹ * unitReindex e S') = 1 := by
    rw [← map_mul, hA, map_one]
  rw [conjugator, transposeUnit_mul, reindex_transpose, permutation_transpose]
  calc
    (permutationUnit K (coordinatePermutation b b' e))⁻¹ *
        unitReindex b (transposeUnit σ (S⁻¹ * unitReindex e S')) *
        (unitReindex b (S⁻¹ * unitReindex e S') * permutationUnit K (coordinatePermutation b b' e)) =
      (permutationUnit K (coordinatePermutation b b' e))⁻¹ *
        (unitReindex b (transposeUnit σ (S⁻¹ * unitReindex e S')) *
          unitReindex b (S⁻¹ * unitReindex e S')) *
        permutationUnit K (coordinatePermutation b b' e) := by group
    _ = 1 := by rw [hB]; group

end Feit.StandardMatrixReindexConjugationR3

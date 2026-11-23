import Feit.MarkedThreeBlockUnipotentR6
import Feit.MarkedUnitaryParabolicProjectionR6
import Feit.SignedHermitianStringCoefficientsR2

/-! Explicit elements in the genuine marked unitary radical. The trace-one
construction and the nonzero skew coefficient work in characteristic two. -/

noncomputable section
namespace Feit.MarkedUnitaryRadicalCoordinatesR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedThreeBlockUnipotentR6
open MarkedUnitaryHyperbolicFormR6 QuadraticFiniteFieldTraceOneR2
open MatrixGraphFrobeniusR3 FiniteUnitaryFixedMatricesR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

theorem sigma_sigma (x : K) : sigma F K hquad (sigma F K hquad x) = x :=
  sigma_involutive F K hquad x

def lowerPartner (X : Matrix (Fin l) (Fin v) K) : Matrix (Fin v) (Fin l) K :=
  fun i j => -sigma F K hquad (X j i)

def rowGram (X : Matrix (Fin l) (Fin v) K) (i j : Fin l) : K :=
  ∑ t, X i t * sigma F K hquad (X j t)

theorem rowGram_sigma (X : Matrix (Fin l) (Fin v) K) (i j : Fin l) :
    sigma F K hquad (rowGram F K hquad l v X j i) = rowGram F K hquad l v X i j := by
  simp only [rowGram, map_sum, map_mul, sigma_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  ring

def traceTop (X : Matrix (Fin l) (Fin v) K) : Matrix (Fin l) (Fin l) K :=
  fun i j => -delta F K hquad * rowGram F K hquad l v X i j

theorem traceTop_relation (X : Matrix (Fin l) (Fin v) K) (i j : Fin l) :
    sigma F K hquad (traceTop F K hquad l v X j i) + traceTop F K hquad l v X i j =
      -rowGram F K hquad l v X i j := by
  simp only [traceTop, map_mul, map_neg, rowGram_sigma]
  have hδ := sigma_delta_add_delta F K hquad
  calc
    -sigma F K hquad (delta F K hquad) * rowGram F K hquad l v X i j +
        -delta F K hquad * rowGram F K hquad l v X i j =
        -(sigma F K hquad (delta F K hquad) + delta F K hquad) *
          rowGram F K hquad l v X i j := by ring
    _ = _ := by rw [hδ]; ring

theorem upperUnit_unitary (X : Matrix (Fin l) (Fin v) K)
    (Z : Matrix (Fin l) (Fin l) K)
    (hZ : ∀ i j, sigma F K hquad (Z j i) + Z i j = -rowGram F K hquad l v X i j) :
    upperUnit K l v X (lowerPartner F K hquad l v X) Z ∈ hyperbolicGU F K hquad l v := by
  have hs (i j : Fin l) : sigma F K hquad ((X * lowerPartner F K hquad l v X) j i) =
      -rowGram F K hquad l v X i j := by
    simp only [Matrix.mul_apply, lowerPartner, map_sum, map_mul, map_neg,
      sigma_sigma, rowGram, mul_neg, Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    ring
  change twisted (sigma F K hquad).toRingEquiv (formUnit K l v) _ = _
  apply Units.ext
  ext i j
  rw [MarkedUnitaryParabolicProjectionR6.twisted_entry]
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals simp [upperUnit, upperMatrix, reversal, hs, lowerPartner,
    Matrix.one_apply, sigma_sigma, eq_comm, -sigma_apply]
  linear_combination hZ i j

theorem upperUnit_mem_radical (X : Matrix (Fin l) (Fin v) K)
    (Z : Matrix (Fin l) (Fin l) K)
    (hZ : ∀ i j, sigma F K hquad (Z j i) + Z i j = -rowGram F K hquad l v X i j) :
    upperUnit K l v X (lowerPartner F K hquad l v X) Z ∈
      MarkedUnitaryParabolicProjectionR6.unipotentRadical F K hquad l v := by
  rw [MarkedUnitaryParabolicProjectionR6.unipotentRadical_eq_inter]
  exact ⟨MarkedThreeBlockUnipotentR6.upperUnit_mem_radical K l v _ _ _,
    upperUnit_unitary F K hquad l v X Z hZ⟩

def rowUnit (X : Matrix (Fin l) (Fin v) K) : ambient K l v :=
  upperUnit K l v X (lowerPartner F K hquad l v X) (traceTop F K hquad l v X)

theorem rowUnit_mem_radical (X : Matrix (Fin l) (Fin v) K) :
    rowUnit F K hquad l v X ∈ MarkedUnitaryParabolicProjectionR6.unipotentRadical F K hquad l v :=
  upperUnit_mem_radical F K hquad l v X _ (traceTop_relation F K hquad l v X)

def centerUnit : ambient K l v :=
  upperUnit K l v 0 0 (fun i j => if i = j then
    SignedHermitianStringCoefficientsR2.skewCoefficient F K hquad else 0)

theorem centerUnit_mem_radical :
    centerUnit F K hquad l v ∈ MarkedUnitaryParabolicProjectionR6.unipotentRadical F K hquad l v := by
  have hy : lowerPartner F K hquad l v (0 : Matrix (Fin l) (Fin v) K) = 0 := by
    ext i j
    simp [lowerPartner, -sigma_apply]
  unfold centerUnit
  rw [← hy]
  apply upperUnit_mem_radical
  intro i j
  by_cases hij : i = j
  · subst j
    simp [rowGram, SignedHermitianStringCoefficientsR2.skewCoefficient_sigma, -sigma_apply]
  · simp [hij, Ne.symm hij, rowGram, -sigma_apply]

end Feit.MarkedUnitaryRadicalCoordinatesR6

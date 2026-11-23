import Feit.E7OrderSixLattice
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The original seven-coordinate sixth-power calculation. The simple-coroot
torus map and the coordinates identifying the original y and central scalar
remain precise root-datum inputs; the parity and sixth-power conclusion are
derived here, for the same map and primitive twelfth root. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalCentralSixthR50
open E7OrderSixLattice

def originalVector : Lattice := ![12,17,24,34,27,18,9]
def halfDifference : Lattice := ![6,9,12,18,15,10,5]

theorem original_parity :
    originalVector = centralVector + (2 : ℤ) • halfDifference := by
  funext i
  fin_cases i <;> norm_num [originalVector, centralVector, halfDifference]

def coordinates {A : Type*} [Group A] (eta : A) (v : Lattice) : Fin 7 → A :=
  fun i => eta ^ v i

theorem original_coordinate_sixth {A : Type*} [Group A]
    (eta epsilon : A) (hEta : eta ^ 6 = epsilon) (hEpsilon : epsilon ^ 2 = 1) :
    coordinates eta originalVector ^ 6 = coordinates epsilon centralVector := by
  funext i
  change (eta ^ originalVector i) ^ 6 = epsilon ^ centralVector i
  have hc : originalVector i = centralVector i + 2 * halfDifference i :=
    congrFun original_parity i
  have he : epsilon ^ (2 : ℤ) = 1 := by simpa using hEpsilon
  calc
    (eta ^ originalVector i) ^ 6 = (eta ^ 6) ^ originalVector i := by
      rw [← zpow_natCast _ 6, ← zpow_mul, Int.mul_comm, zpow_mul, zpow_natCast]
    _ = epsilon ^ centralVector i := by
      rw [hEta, hc, zpow_add, zpow_mul, he]
      simp

theorem original_torus_sixth {A D : Type*} [Group A] [Group D]
    (torus : (Fin 7 → A) →* D) (eta epsilon : A)
    (hEta : eta ^ 6 = epsilon) (hEpsilon : epsilon ^ 2 = 1) :
    torus (coordinates eta originalVector) ^ 6 =
      torus (coordinates epsilon centralVector) := by
  rw [← map_pow, original_coordinate_sixth eta epsilon hEta hEpsilon]

theorem primitive_twelve_sixth {K : Type*} [Field K]
    (eta : Kˣ) (hEta : IsPrimitiveRoot (eta : K) 12) : eta ^ 6 = (-1 : Kˣ) := by
  apply Units.ext
  simpa using (hEta.pow (by decide) (show 12 = 6 * 2 by decide)).eq_neg_one_of_two_right

/-- The original source supplies only its coordinate dictionary, not hy6. -/
theorem original_central_sixth {K D : Type*} [Field K] [Group D]
    (torus : (Fin 7 → Kˣ) →* D) (eta : Kˣ)
    (hEta : IsPrimitiveRoot (eta : K) 12) (y z : D)
    (hy : y = torus (coordinates eta originalVector))
    (hz : z = torus (coordinates (-1 : Kˣ) centralVector)) : y ^ 6 = z := by
  rw [hy, hz]
  exact original_torus_sixth torus eta (-1) (primitive_twelve_sixth eta hEta) (by simp)

#check _root_.Feit.E7OrderSixOriginalCentralSixthR50.original_central_sixth
end Feit.E7OrderSixOriginalCentralSixthR50

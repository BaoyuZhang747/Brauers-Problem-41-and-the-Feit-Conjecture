import Feit.E7A1D6OriginalPositiveBoundR58
import Feit.RootBaseSpanSignsR15

/-! The positive-root bound on the SAME original E7 root dictionary.
Signed expansion in the actual named base supplies nonnegative integral
coordinates. Evaluation at the same dual parameter supplies parity in the
actual odd-characteristic value field. The retained Cartan calculation then
gives the current five-vector bound. The exact original normalized root norm,
base exhaustion and coordinate/evaluation interpretation remain explicit.
No positive-coordinate or candidate-bound outcome is supplied. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.E7A1D6OriginalPositiveRootsR58
open E7OrderSixLattice E7A1D6OriginalRelativeQuotientR58
  E7A1D6OriginalPositiveFamilyR58 E7A1D6OriginalPositiveBoundR58

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y}

/-- Positivity is transferred from the original base, not a separate lattice premise. -/
theorem positive_lattice_coordinates
    (b : P.Base) (coordinates : X ≃ₗ[ℚ] RationalSpace) (simple : Fin 7 → I)
    (hsimple : ∀ i, coordinates (P.root (simple i)) = coordinateVector i)
    (hbase : b.support = Finset.univ.image simple)
    (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (a : I) (ha : b.IsPos a) : ∀ i, 0 ≤ z a i := by
  obtain ⟨c, hc, hpos, _⟩ := RootBaseSpanSignsR15.exists_signed_expansion b a
  intro i
  have hcoordinate : 0 ≤ coordinates (P.root a) i := by
    rw [hc]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (hpos ha j)
    have hj' : j ∈ Finset.univ.image simple := by rw [← hbase]; exact hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj'
    rw [hsimple]
    simp only [coordinateVector, Pi.single_apply]
    split_ifs <;> norm_num
  rw [hz a] at hcoordinate
  change (0 : ℚ) ≤ (z a i : ℚ) at hcoordinate
  exact_mod_cast hcoordinate

/-- This is the exact positive-bound field of the original relative dictionary,
derived using the SAME root, integer coordinates, base and dual evaluation. -/
theorem positive_root_bound
    (b : P.Base) (coordinates : X ≃ₗ[ℚ] RationalSpace) (simple : Fin 7 → I)
    (hsimple : ∀ i, coordinates (P.root (simple i)) = coordinateVector i)
    (hbase : b.support = Finset.univ.image simple)
    (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hnorm : ∀ a, cartanNorm (coordinates (P.root a)) = 2)
    {K : Type*} [Field K] (sEvaluation : I → Kˣ)
    (hparity : ∀ a, sEvaluation a = (-1 : Kˣ) ^ (z a 0))
    (hodd : (-1 : Kˣ) ≠ 1)
    (a : I) (ha : b.IsPos a) (hs : sEvaluation a = 1) :
    coordinateMap (coordinates (P.root a)) = 0 ∨
      coordinateMap (coordinates (P.root a)) ∈ positiveCandidates := by
  have heven : Even (z a 0) := by
    by_contra h
    have hp : (-1 : Kˣ) ^ (z a 0) = 1 := (hparity a).symm.trans hs
    rw [neg_one_zpow_eq_ite, if_neg h] at hp
    exact hodd hp
  have hn : cartanNorm (integralEmbedding (z a)) = 2 := by
    rw [← hz a]
    exact hnorm a
  rw [hz a]
  exact positive_bound (z a) heven.two_dvd
    (positive_lattice_coordinates b coordinates simple hsimple hbase z hz a ha) hn

end Feit.E7A1D6OriginalPositiveRootsR58

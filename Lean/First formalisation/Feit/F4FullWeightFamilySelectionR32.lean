import Feit.F4RationalGradedFamilyR31
import Feit.FiniteLaurentCoefficientExtractionR32
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Selection from the complete original isotypic filtration. Degree, integral
weight and multiplicity are independent coordinates. The original geometric
interpretation and normalized all-power trace remain explicit source seams. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4FullWeightFamilySelectionR32
open CyclicQuotientActionExtension F4RationalGradedPullbackR31
set_option Elab.async false

variable {A B K : Type*} [Group A] [Finite A] [Field K]
  (N : Subgroup A) [N.Normal] (a : A) (m : ℕ)
  (D : Geometry (B := B) (conjugationAction N a) m)
  (xi u : Kˣ) (thetaK : N → K)

/-- Every quotient in the SAME finite isotypic filtration, before choosing a weight. -/
structure FullData where
  count : ℕ
  degree : Fin count → ℕ
  weight : Fin count → ℤ
  dimension : Fin count → ℕ
  multiplicity : Fin count → ℕ
  pullback : ∀ i, (admissible D)ᵐᵒᵖ →* Module.End K (Fin (dimension i) → K)
  scalarF : ∀ i, pullback i (MulOpposite.op (admissibleFrobenius D)) =
    (ModularCyclicExtension.scalarUnit (xi * u ^ weight i)).val
  isotypicTrace : ∀ i n, (normal D (pullback i)).character n =
    (multiplicity i : K) * thetaK n

variable (F : FullData N a m D xi u thetaK)

/-- All quotients of the chosen weight, reindexed once and with their original degrees. -/
def selectedData (j : ℕ) : F4RationalGradedFamilyR31.Data N a m D (xi * u ^ j) thetaK := by
  classical
  let I := {i : Fin F.count // F.weight i = (j : ℤ)}
  let e := (Fintype.equivFin I).symm
  refine { count := Fintype.card I
           degree := fun k => F.degree (e k).val
           dimension := fun k => F.dimension (e k).val
           multiplicity := fun k => F.multiplicity (e k).val
           pullback := fun k => F.pullback (e k).val
           scalarF := ?_
           isotypicTrace := ?_ }
  · intro k
    rw [F.scalarF, (e k).property, zpow_natCast]
  · intro k n
    exact F.isotypicTrace (e k).val n

theorem selected_signed_sum (j : ℕ) :
    (∑ k, (-1 : ℤ) ^ (selectedData N a m D xi u thetaK F j).degree k *
      ((selectedData N a m D xi u thetaK F j).multiplicity k : ℤ)) =
    ∑ i, if F.weight i = (j : ℤ) then
      (-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) else 0 := by
  classical
  let I := {i : Fin F.count // F.weight i = (j : ℤ)}
  let e := (Fintype.equivFin I).symm
  change (∑ k, (-1 : ℤ) ^ F.degree (e k).val * (F.multiplicity (e k).val : ℤ)) = _
  rw [e.sum_comp (fun i : I => (-1 : ℤ) ^ F.degree i.val * (F.multiplicity i.val : ℤ))]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin F.count => F.weight i = (j : ℤ)))
    (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun i => (-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ))).symm

/-- Kill the same common root on a positive divisor of its order and the genuine
trace period, and reflect the full Laurent identity through the actual Q-to-K map. -/
theorem trace_to_rational_evaluations [Algebra ℚ K]
    {l : ℕ} (z c : Fin l → ℤ) (P : Polynomial ℚ) (q M o : ℕ)
    (hM : 0 < M) (ho : 0 < o) (hu : (u : K) = algebraMap ℚ K (q : ℚ))
    (hxi : xi ^ o = 1)
    (htrace : ∀ r : ℕ, 0 < r → M ∣ r →
      (∑ i, (c i : K) * ((xi * u ^ z i : Kˣ) : K) ^ r) =
        (xi : K) ^ r * algebraMap ℚ K (P.eval ((q : ℚ) ^ r))) :
    ∀ t : ℕ, 0 < t →
      (∑ i, (c i : ℚ) * ((q : ℚ) ^ ((o * M) * t)) ^ z i) =
        P.eval ((q : ℚ) ^ ((o * M) * t)) := by
  intro t ht
  have hroot : xi ^ ((o * M) * t) = 1 := by
    rw [Nat.mul_assoc, pow_mul, hxi, one_pow]
  have hrootK : (xi : K) ^ ((o * M) * t) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v : Kˣ => (v : K)) hroot
  have hstep (i : Fin l) :
      ((xi * u ^ z i : Kˣ) : K) ^ ((o * M) * t) =
        ((u : K) ^ ((o * M) * t)) ^ z i := by
    have hunit : (xi * u ^ z i) ^ ((o * M) * t) =
        (u ^ ((o * M) * t)) ^ z i := by
      rw [mul_pow, hroot, one_mul]
      simpa only [zpow_natCast] using (zpow_comm u (z i) (((o * M) * t : ℕ) : ℤ))
    simpa only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val] using
      congrArg (fun v : Kˣ => (v : K)) hunit
  have hraw := htrace ((o * M) * t) (Nat.mul_pos (Nat.mul_pos ho hM) ht)
    ⟨o * t, by ac_rfl⟩
  rw [hrootK, one_mul] at hraw
  simp_rw [hstep] at hraw
  apply (algebraMap ℚ K).injective
  simpa only [map_sum, map_mul, map_intCast, map_zpow₀, map_pow, ← hu] using hraw

/-- The selected signed multiplicity is derived from the full trace and the
native polynomial coefficient; it is never supplied as a geometric input. -/
theorem selected_signed_degree_eq [Algebra ℚ K]
    (P : Polynomial ℚ) (q M o j : ℕ) (hq : 2 ≤ q) (hM : 0 < M) (ho : 0 < o)
    (hu : (u : K) = algebraMap ℚ K (q : ℚ)) (hxi : xi ^ o = 1)
    (htrace : ∀ r : ℕ, 0 < r → M ∣ r →
      (∑ i, (((-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) : ℤ) : K) *
        ((xi * u ^ F.weight i : Kˣ) : K) ^ r) =
      (xi : K) ^ r * algebraMap ℚ K (P.eval ((q : ℚ) ^ r)))
    (d : ℤ) (hcoeff : P.coeff j = (d : ℚ)) :
    (∑ k, (-1 : ℤ) ^ (selectedData N a m D xi u thetaK F j).degree k *
      ((selectedData N a m D xi u thetaK F j).multiplicity k : ℤ)) = d := by
  let c : Fin F.count → ℤ := fun i => (-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ)
  have hall := trace_to_rational_evaluations xi u F.weight c P q M o hM ho hu hxi htrace
  have hc := FiniteLaurentCoefficientExtractionR32.coeff_eq_of_laurent_evaluations
    F.weight c P q (o * M) hq (Nat.mul_pos ho hM) hall j
  rw [hcoeff] at hc
  rw [selected_signed_sum]
  apply Int.cast_injective (α := ℚ)
  simpa only [c, Int.cast_sum, Int.cast_ite, Int.cast_zero] using hc

#check selected_signed_sum
#check trace_to_rational_evaluations
#check selected_signed_degree_eq

end Feit.F4FullWeightFamilySelectionR32

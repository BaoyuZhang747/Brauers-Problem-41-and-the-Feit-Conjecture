import Feit.CarterCoefficientIntertwinerR15
import Feit.InducedRepresentation

/-! The actual coefficient-average operator has zero trace away from the
identity parabolic cell. The proof computes its finite-coordinate diagonal
after the genuine averaging projection; no trace or spectral premise. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterCoefficientTraceZeroR16
open Representation CarterCoefficientIntertwinerR15 RadicalAverageTranslationR14
open ParabolicLeviProjectionR13

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem projection_single_zero (P U : Subgroup G) (hUP : U ≤ P)
    (X : Representation ℂ P V) (n : G) (hn : n ∉ P)
    (u : U) (x : G) (v : V) :
    (inductionProjection P X (Pi.single x v)).val (n⁻¹ * (u : G) * x) = 0 := by
  rw [inductionProjection_apply]
  suffices h : (∑ p : P, X p ((Pi.single x v : G → V)
      ((p : G)⁻¹ * (n⁻¹ * (u : G) * x)))) = 0 by rw [h, smul_zero]
  apply Finset.sum_eq_zero
  intro p _
  have hne : (p : G)⁻¹ * (n⁻¹ * (u : G) * x) ≠ x := by
    intro he
    have hmul : n⁻¹ * (u : G) = (p : G) :=
      mul_right_cancel (inv_mul_eq_iff_eq_mul.mp he)
    have hni : n⁻¹ ∈ P := by
      rw [(eq_mul_inv_iff_mul_eq).mpr hmul]
      exact P.mul_mem p.property (P.inv_mem (hUP u.property))
    exact hn (P.inv_mem_iff.mp hni)
  rw [Pi.single_eq_of_ne hne, map_zero]

def ambient (P U : Subgroup G) (X : Representation ℂ P V)
    (n : G) (T : Module.End ℂ V) : Module.End ℂ (G → V) :=
  (coefficientTheta U n T).comp
    ((coindV P.subtype X).subtype.comp (inductionProjection P X))

theorem ambient_diagonal (P U : Subgroup G) (hUP : U ≤ P)
    (X : Representation ℂ P V) (n : G) (hn : n ∉ P)
    (T : Module.End ℂ V) (x : G) :
    (LinearMap.proj x).comp ((ambient P U X n T).comp
      (LinearMap.single ℂ (fun _ : G => V) x)) = 0 := by
  apply LinearMap.ext
  intro v
  change T (theta (K := ℂ) U n (inductionProjection P X (Pi.single x v)).val x) = 0
  rw [theta_apply]
  simp only [projection_single_zero P U hUP X n hn, Finset.sum_const_zero,
    smul_zero, map_zero]

theorem trace_ambient (P U : Subgroup G) (hUP : U ≤ P)
    (X : Representation ℂ P V) (n : G) (hn : n ∉ P) (T : Module.End ℂ V) :
    LinearMap.trace ℂ (G → V) (ambient P U X n T) = 0 := by
  rw [trace_finite_pi]
  simp only [ambient_diagonal P U hUP X n hn, map_zero, Finset.sum_const_zero]

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation ℂ L V)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (T : Module.End ℂ V)
  (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))

theorem trace_coefficientThetaMap (hout : n ∉ P) :
    LinearMap.trace ℂ
      (coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ))
      (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT).toLinearMap = 0 := by
  let X := inflate P L U hLP hUP hdis hfactor ρ
  let A := (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT).toLinearMap
  have he : (coindV P.subtype X).subtype.comp (A.comp (inductionProjection P X)) =
      ambient P U X n T := by
    apply LinearMap.ext
    intro f
    funext x
    rfl
  have ht : LinearMap.trace ℂ (G → V) (ambient P U X n T) =
      LinearMap.trace ℂ (coindV P.subtype X) A := by
    rw [← he, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      inductionProjection_subtype]
    rfl
  exact ht.symm.trans (trace_ambient P U hUP X n hout T)

end Feit.CarterCoefficientTraceZeroR16

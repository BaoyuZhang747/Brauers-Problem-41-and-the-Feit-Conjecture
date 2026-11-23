import Feit.FiniteHeisenbergCharacterR2
import Feit.IsotypicStabilizerTraceR2

/-!
# Exact finite Heisenberg projector normalization

For the constructed irreducible eta, its actual values and square degree turn
the eta projector into the literal theta average over the normal subgroup.
All normalizations are derived.  The companion multiplicity functional has
the nonzero positive integer factor eta.degree; no source value is assumed.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement

namespace Feit.HeisenbergProjectorNormalizationR4
open FiniteHeisenbergCharacterR2

variable {U : Type*} [Group U] [Finite U] (N : Subgroup U) [N.Normal]
  (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

local notation "η" => character N θ hinv hcomm hradical
local instance : Fintype U := Fintype.ofFinite U
local instance : Fintype N := Fintype.ofFinite N

theorem degree_card : (η).degree ^ 2 * Nat.card N = Nat.card U := by
  rw [character_degree_sq, N.index_mul_card]

theorem coefficient : ((η).degree : ℂ) / (Nat.card U : ℂ) * ((η).degree : ℂ) =
    (Nat.card N : ℂ)⁻¹ := by
  have hd : ((η).degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (η).degree_pos.ne'
  have hn : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : ((η).degree : ℂ)^2 * (Nat.card N : ℂ) = (Nat.card U : ℂ) := by
    exact_mod_cast degree_card N θ hinv hcomm hradical
  rw [← hc]
  field_simp

theorem weighted_sum {W : Type*} [AddCommGroup W] [Module ℂ W] (f : U → W) :
    ∑ u : U, η u⁻¹ • f u = ((η).degree : ℂ) •
      ∑ n : N, (θ n⁻¹ : ℂ) • f n := by
  have hsum : ∑ u : U, η u⁻¹ • f u = ∑ n : N, η (n.val)⁻¹ • f n := by
    calc
      _ = ∑ u : U, if u ∈ N then η u⁻¹ • f u else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u ∈ N
        · rw [if_pos hu]
        · rw [if_neg hu, character_off_normal N θ hinv hcomm hradical u⁻¹
            (fun h => hu (by simpa using N.inv_mem h)), zero_smul]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp) _
  rw [hsum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [show η (n.val)⁻¹ = ((η).degree : ℂ) * (θ n⁻¹ : ℂ) from
    character_on_normal N θ hinv hcomm hradical n⁻¹, mul_smul]

/-- The literal eta projector sum equals the theta average on the same module. -/
theorem normalized_weighted_sum {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : U → W) :
    (((η).degree : ℂ) / (Nat.card U : ℂ)) • (∑ u : U, η u⁻¹ • f u) =
      (Nat.card N : ℂ)⁻¹ • ∑ n : N, (θ n⁻¹ : ℂ) • f n := by
  rw [weighted_sum N θ hinv hcomm hradical, smul_smul,
    coefficient N θ hinv hcomm hradical]

/-- Equality of the actual endomorphisms, before taking traces or selecting
any ambient constituent. -/
theorem operator_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ U V) :
    IsotypicCharacterProjectorR2.operator (η).realization.representation ρ =
      (Nat.card N : ℂ)⁻¹ • ∑ n : N, (θ n⁻¹ : ℂ) • ρ n := by
  unfold IsotypicCharacterProjectorR2.operator
  have he : (η).realization.representation.character = (η : U → ℂ) :=
    (η).realization_character
  rw [he, Irr.apply_one]
  exact normalized_weighted_sum N θ hinv hcomm hradical ρ

/-- Exact nonzero integer normalization of the actual eta pairing. -/
theorem theta_average_eq_degree_mul_pairing (f : U → ℂ) :
    (Nat.card N : ℂ)⁻¹ * ∑ n : N, (θ n⁻¹ : ℂ) * f n =
      ((η).degree : ℂ) * characterInnerProduct (η : U → ℂ) f := by
  have h := normalized_weighted_sum N θ hinv hcomm hradical f
  simp only [smul_eq_mul] at h
  rw [characterInnerProduct]
  rw [← h]
  simp only [div_eq_mul_inv, mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro u _
  exact mul_comm _ _

/-- The normalization is a positive integer, hence a nonzero rational scalar. -/
theorem degree_factor_pos : (0 : ℚ) < (η).degree := by
  exact_mod_cast (η).degree_pos

/-- Multiplying by the derived normalization does not change membership in
any actual intermediate field of the complex numbers. -/
theorem theta_average_mem_iff (K : IntermediateField ℚ ℂ) (f : U → ℂ) :
    (Nat.card N : ℂ)⁻¹ * ∑ n : N, (θ n⁻¹ : ℂ) * f n ∈ K ↔
      characterInnerProduct (η : U → ℂ) f ∈ K := by
  rw [theta_average_eq_degree_mul_pairing N θ hinv hcomm hradical]
  constructor
  · intro h
    have hd : ((η).degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (η).degree_pos.ne'
    have hh := K.mul_mem (K.inv_mem (K.natCast_mem (η).degree)) h
    simpa only [← mul_assoc, inv_mul_cancel₀ hd, one_mul] using hh
  · exact fun h => K.mul_mem (K.natCast_mem (η).degree) h

end Feit.HeisenbergProjectorNormalizationR4

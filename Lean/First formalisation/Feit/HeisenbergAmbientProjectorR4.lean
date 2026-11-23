import Feit.HeisenbergProjectorNormalizationR4
import Feit.FiniteHeisenbergInductionR3
import Feit.CoprimeWeightedCosetAverageR3

/-!
# The original ambient eta projector as an actual U2 average

The normal subgroup is its literal image inside the ambient finite group;
the line is transported by the canonical image equivalence.  The isotypic
space and stabilizer representation are the existing constructed ones.
The last statement exposes the still separate centralizer-slice hypothesis.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement

namespace Feit.HeisenbergAmbientProjectorR4
open FiniteHeisenbergCharacterR2 FiniteHeisenbergInductionR3
open IsotypicStabilizerTraceR2

variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (U : Subgroup A) (N : Subgroup U) [N.Normal] (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

local notation "η" => character N θ hinv hcomm hradical
local notation "D" => ambientNormal U N
local notation "ϑ" => ambientLine U N θ
local instance : Fintype U := Fintype.ofFinite U
local instance : Fintype N := Fintype.ofFinite N
local instance : Fintype D := Fintype.ofFinite D

omit [N.Normal] in
/-- Reindexing retains the actual subgroup elements and line values. -/
theorem normal_sum {W : Type*} [AddCommGroup W] [Module ℂ W] (f : A → W) :
    ∑ n : N, (θ n⁻¹ : ℂ) • f n.val.val =
      ∑ d : D, (ϑ d⁻¹ : ℂ) • f d.val := by
  refine Fintype.sum_equiv (normalEquiv U N).toEquiv _ _ ?_
  intro n
  have he : ϑ ((normalEquiv U N n)⁻¹) = θ n⁻¹ := by
    change θ ((normalEquiv U N).symm ((normalEquiv U N n)⁻¹)) = _
    rw [map_inv, MulEquiv.symm_apply_apply]
  change (θ n⁻¹ : ℂ) • f n.val.val =
    (ϑ ((normalEquiv U N n)⁻¹) : ℂ) • f (normalEquiv U N n).val
  rw [he]
  rfl

omit [FiniteDimensional ℂ V] in
/-- The literal original ambient projector, as an endomorphism of the same V. -/
theorem projector_eq (ρ : Representation ℂ A V) :
    projector ρ U η = (Nat.card D : ℂ)⁻¹ •
      ∑ d : D, (ϑ d⁻¹ : ℂ) • ρ d := by
  unfold projector
  rw [HeisenbergProjectorNormalizationR4.operator_eq]
  change (Nat.card N : ℂ)⁻¹ • (∑ n : N, (θ n⁻¹ : ℂ) • ρ n.val.val) = _
  rw [normal_sum U N θ ρ, Nat.card_congr (normalEquiv U N).toEquiv]

/-- The actual stabilizer trace is exactly the theta average, including its
full normalization and without a multiplicity-one premise. -/
theorem character_formula (ρ : Representation ℂ A V) (y : stabilizer U η) :
    (representation ρ U η).character y = (Nat.card D : ℂ)⁻¹ *
      ∑ d : D, (ϑ d⁻¹ : ℂ) * ρ.character (inclusion U η y * d.val) := by
  rw [IsotypicStabilizerTraceR2.character_formula, Irr.apply_one]
  have h := HeisenbergProjectorNormalizationR4.normalized_weighted_sum
    N θ hinv hcomm hradical (fun u : U => ρ.character (inclusion U η y * u.val))
  simp only [smul_eq_mul] at h
  rw [h, Nat.card_congr (normalEquiv U N).toEquiv]
  congr 1
  simpa only [smul_eq_mul] using
    normal_sum U N θ (fun a : A => ρ.character (inclusion U η y * a))

/-- Conditional exact centralizer reduction for that same original isotypic
trace.  Only the geometric slice is still exposed; the projector, theta
normalization, coprime separation and class counts are already proved. -/
theorem character_centralizer_formula (ρ : Representation ℂ A V)
    (y : stabilizer U η) (z : Subgroup.normalizer (D : Set A))
    (hz : z.val = inclusion U η y)
    (hθz : ∀ d : D, ϑ ((ambientNormal U N).normalizerMonoidHom z d) = ϑ d)
    (hcop : (Nat.card D).Coprime (orderOf z.val))
    (hslice : CoprimeWeightedCosetAverageR3.HasCentralizerSlice D z) :
    (representation ρ U η).character y =
      (Nat.card (CoprimeWeightedCosetAverageR3.centralizer D z) : ℂ)⁻¹ *
        ∑ v : CoprimeWeightedCosetAverageR3.centralizer D z,
          (ϑ v.val⁻¹ : ℂ) * ρ.character (z.val * v.val.val) := by
  rw [character_formula U N θ hinv hcomm hradical ρ y, ← hz]
  exact CoprimeWeightedCosetAverageR3.character_average D z ϑ hθz ρ hcop hslice

end Feit.HeisenbergAmbientProjectorR4

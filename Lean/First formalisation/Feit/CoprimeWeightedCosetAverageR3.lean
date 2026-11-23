import Feit.CoprimeCentralizerSeparationR3

/-!
# Actual linear-character weights in the coprime coset average

The sum is over a literal finite subgroup and its actual centralizer.  Linear
character invariance and the ambient class-function property prove invariance
of the entire summand under twisted conjugation.  Coset-slice existence remains
explicit: this file does not assume or conclude the source value of beta, and
does not invoke the separately reviewed complement-conjugacy input.
-/

noncomputable section
open scoped BigOperators Classical

namespace Feit.CoprimeWeightedCosetAverageR3
open TwistedCentralizerAverageR3 CoprimeCentralizerSeparationR3

variable {A : Type*} [Group A] (U : Subgroup A)
  (z : Subgroup.normalizer (U : Set A))

abbrev centralizer : Subgroup U := fixed (inverseConjugation U z)

theorem mem_centralizer_iff (v : U) :
    v ∈ centralizer U z ↔ Commute z.val v.val := fixed_iff_commute U z v

/-- The slice premise is literal conjugacy in the given ambient group. -/
def HasCentralizerSlice : Prop :=
  ∀ u : U, ∃ (a v : U), Commute z.val v.val ∧
    a.val * (z.val * v.val) * a.val⁻¹ = z.val * u.val

theorem twist_surjective (hslice : HasCentralizerSlice U z) :
    ∀ u : U, ∃ (a : U) (v : centralizer U z),
      twist (inverseConjugation U z) a v.val = u := by
  intro u
  obtain ⟨a, v, hv, he⟩ := hslice u
  refine ⟨a, ⟨v, (fixed_iff_commute U z v).mpr hv⟩, ?_⟩
  apply Subtype.ext
  change ((inverseConjugation U z a : U) : A) * v.val * a.val⁻¹ = u.val
  rw [inverseConjugation_val]
  calc
    _ = z.val⁻¹ * (a.val * (z.val * v.val) * a.val⁻¹) := by group
    _ = u.val := by rw [he]; group

variable (θ : U →* ℂˣ)
  (hθ : ∀ u : U, θ (U.normalizerMonoidHom z u) = θ u)

include hθ in
theorem theta_inverseConjugation (u : U) :
    θ (inverseConjugation U z u) = θ u := by
  have h := hθ (inverseConjugation U z u)
  have he : U.normalizerMonoidHom z (inverseConjugation U z u) = u := by
    change (U.normalizerMonoidHom z * U.normalizerMonoidHom z⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he] at h
  exact h.symm

include hθ in
theorem theta_twist (a v : U) :
    θ (twist (inverseConjugation U z) a v) = θ v := by
  simp only [twist, map_mul, map_inv, theta_inverseConjugation U z θ hθ]
  simp [mul_comm, mul_left_comm, mul_assoc]

variable (f : A → ℂ) (hf : ∀ a x : A, f (a * x * a⁻¹) = f x)

include hθ hf in
theorem weighted_twist (a : U) (v : centralizer U z) :
    (θ (twist (inverseConjugation U z) a v.val)⁻¹ : ℂ) *
        f (z.val * (twist (inverseConjugation U z) a v.val : U)) =
      (θ v.val⁻¹ : ℂ) * f (z.val * v.val.val) := by
  have ht : θ (twist (inverseConjugation U z) a v.val)⁻¹ = θ v.val⁻¹ := by
    rw [map_inv, map_inv, theta_twist U z θ hθ]
  rw [ht]
  congr 1
  have he : z.val * (twist (inverseConjugation U z) a v.val : U) =
      a.val * (z.val * v.val.val) * a.val⁻¹ := by
    change z.val * (((inverseConjugation U z a : U) : A) * v.val.val * a.val⁻¹) = _
    rw [inverseConjugation_val]
    group
  rw [he, hf]

variable [Finite U]
local instance : Fintype U := Fintype.ofFinite U
local instance : Fintype (centralizer U z) := Fintype.ofFinite _

include hθ hf in
/-- Exact class-counting normalization.  The geometric slice existence remains
visible, while separation, fiber sizes and summand invariance are derived. -/
theorem weighted_average (hcop : (Nat.card U).Coprime (orderOf z.val))
    (hslice : HasCentralizerSlice U z) :
    (Nat.card U : ℂ)⁻¹ * ∑ u : U, (θ u⁻¹ : ℂ) * f (z.val * u.val) =
      (Nat.card (centralizer U z) : ℂ)⁻¹ *
        ∑ v : centralizer U z, (θ v.val⁻¹ : ℂ) * f (z.val * v.val.val) := by
  exact average (inverseConjugation U z) (separation U z hcop)
    (twist_surjective U z hslice) (fun u => (θ u⁻¹ : ℂ) * f (z.val * u.val))
    (weighted_twist U z θ hθ f hf)

include hθ in
/-- The same identity for a genuine representation trace. -/
theorem character_average {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V)
    (hcop : (Nat.card U).Coprime (orderOf z.val)) (hslice : HasCentralizerSlice U z) :
    (Nat.card U : ℂ)⁻¹ * ∑ u : U, (θ u⁻¹ : ℂ) * ρ.character (z.val * u.val) =
      (Nat.card (centralizer U z) : ℂ)⁻¹ *
        ∑ v : centralizer U z, (θ v.val⁻¹ : ℂ) * ρ.character (z.val * v.val.val) := by
  exact weighted_average U z θ hθ ρ.character (fun a x => ρ.char_conj x a) hcop hslice

end Feit.CoprimeWeightedCosetAverageR3

import Feit.ConductorWidthThielForms

/-! The exact A-indexed Fourier values of the original Thiel character. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Thiel
open Monomial
variable (m : ℕ) [NeZero m]
local instance traceIndexFintype : Fintype (Index m) := Fintype.ofFinite _

def phase (k : ZMod m) : ℂ := (coefficient m (cyclicAddChar m k) : ℂ)

def fourier (k : ZMod m) (ε : Sign m) : ℂ :=
  ∑ a : Index m, phase m (k * (a.val : ZMod m)) * ((ε a : ℂˣ) : ℂ)

theorem normalForm_character (δ : QuadraticSigns) (k : ZMod m)
    (ε : Sign m) (b : Index m) :
    (Monomial.representation (regularAction (Index m)) (coefficient m)).character
      (normalForm m δ k ε b) =
      if b = 1 then ((δ : ℂˣ) : ℂ) * fourier m k ε else 0 := by
  by_cases hb : b = 1
  · subst b
    rw [if_pos rfl]
    change (Monomial.representation (regularAction (Index m)) (coefficient m)).character
      (PermutationWreathProduct.baseEmbedding _) = _
    rw [character_base]
    simp only [fourier, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [coefficient, normalForm, signInclusion, phase, mul_assoc]
  · rw [if_neg hb]
    exact regular_character_eq_zero (coefficient m) _ hb

def value (k : ZMod m) (ε : Sign m) : group m :=
  ⟨normalForm m 1 k ε 1, normalForm_one_sign_mem m k ε 1⟩

theorem ordinary_value (k : ZMod m) (ε : Sign m) :
    (ordinary m).character (value m k ε) = fourier m k ε := by
  rw [ordinary_character]
  change (Monomial.representation (regularAction (Index m)) (coefficient m)).character
    (normalForm m 1 k ε 1) = _
  rw [normalForm_character]
  simp

theorem all_values (g : group m) : (ordinary m).character g = 0 ∨
    ∃ (δ : QuadraticSigns) (k : ZMod m) (ε : Sign m),
      (ordinary m).character g = ((δ : ℂˣ) : ℂ) * fourier m k ε := by
  obtain ⟨δ, k, ε, b, he⟩ := exists_normalForm m g
  have ht : (ordinary m).character g =
      if b = 1 then ((δ : ℂˣ) : ℂ) * fourier m k ε else 0 := by
    rw [ordinary_character]
    change (Monomial.representation (regularAction (Index m)) (coefficient m)).character
      (g : Ambient m) = _
    rw [he, normalForm_character]
  by_cases hb : b = 1
  · exact Or.inr ⟨δ, k, ε, ht.trans (if_pos hb)⟩
  · exact Or.inl (ht.trans (if_neg hb))

theorem fourier_mul (k : ZMod m) (ε : Sign m) (b : Index m) :
    fourier m (k * (b.val : ZMod m)) ε = ((ε b : ℂˣ) : ℂ) * fourier m k ε := by
  have hb : ((ε b : ℂˣ) : ℂ) ^ 2 = 1 := (mem_rootsOfUnity' 2 (ε b).val).mp (ε b).property
  simp only [fourier, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft b)
  intro a
  change phase m (k * (b.val : ZMod m) * (a.val : ZMod m)) * ((ε a : ℂˣ) : ℂ) =
    ((ε b : ℂˣ) : ℂ) * (phase m (k * ((b * a).val : ZMod m)) *
      ((ε (b * a) : ℂˣ) : ℂ))
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  rw [mul_assoc k]
  calc
    _ = ((ε b : ℂˣ) : ℂ) ^ 2 *
        (phase m (k * ((b.val : ZMod m) * (a.val : ZMod m))) * ((ε a : ℂˣ) : ℂ)) := by
      rw [hb, one_mul]
    _ = _ := by ring

end Feit.ConductorWidth.Thiel

import Feit.ConductorWidthFieldsDual
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Actual quotient characters and the perturbation used to exclude cyclic
local groups of order greater than two in threshold rigidity. -/

noncomputable section
namespace Feit.ConductorWidth
open scoped Classical

variable {A : Type*} [CommGroup A] [Finite A]

/-- A subgroup outside U is detected by a genuine complex character which
is trivial on U, obtained by separation in the actual quotient A/U. -/
theorem exists_annihilator_not_mem_of_not_le (U H : Subgroup A) (hnot : ¬ H ≤ U) :
    ∃ θ : A →* ℂˣ, θ ∈ annihilator U ∧ θ ∉ annihilator H := by
  obtain ⟨a, ha, hna⟩ := SetLike.not_le_iff_exists.mp hnot
  have hq : (QuotientGroup.mk a : A ⧸ U) ≠ 1 := fun h =>
    hna ((QuotientGroup.eq_one_iff a).mp h)
  obtain ⟨ψ, hψ⟩ := complexDual_separates hq
  let θ : A →* ℂˣ := ψ.comp (QuotientGroup.mk' U)
  refine ⟨θ, ?_, ?_⟩
  · intro u hu
    change ψ (QuotientGroup.mk u) = 1
    rw [(QuotientGroup.eq_one_iff u).mpr hu, map_one]
  · intro h
    exact hψ (h a ha)

/-- Perturb one position, if needed, to detect H while retaining all old
values on U. The tuple is nonempty, as k-1 is when k>=2 in the manuscript. -/
theorem exists_preserving_tuple_detects (U H : Subgroup A) (hnot : ¬ H ≤ U)
    {n : ℕ} (hn : 0 < n) (η : Fin n → A →* ℂˣ) :
    ∃ η' : Fin n → A →* ℂˣ,
      (∀ i : Fin n, ∀ u ∈ U, η' i u = η i u) ∧
        ∃ i : Fin n, η' i ∉ annihilator H := by
  classical
  by_cases hdet : ∃ i : Fin n, η i ∉ annihilator H
  · exact ⟨η, fun _ _ _ => rfl, hdet⟩
  obtain ⟨θ, hθU, hθH⟩ := exists_annihilator_not_mem_of_not_le U H hnot
  obtain ⟨a, ha, hθa⟩ := (not_mem_annihilator H θ).mp hθH
  let i₀ : Fin n := ⟨0, hn⟩
  let η' (i : Fin n) : A →* ℂˣ := if i = i₀ then θ * η i else η i
  have hηH : η i₀ ∈ annihilator H := by
    by_contra h
    exact hdet ⟨i₀, h⟩
  refine ⟨η', ?_, i₀, ?_⟩
  · intro i u hu
    dsimp only [η']
    split_ifs
    · rw [MonoidHom.mul_apply, hθU u hu, one_mul]
    · rfl
  · intro h
    have hv : θ a * η i₀ a = 1 := by simpa [η'] using h a ha
    rw [hηH a ha, mul_one] at hv
    exact hθa hv

/-- A cyclic subgroup of order greater than two cannot lie in an
exponent-two subgroup. This uses a literal generator of the cyclic group. -/
theorem cyclic_not_le_of_two_lt_card (U H : Subgroup A) [IsCyclic H]
    (hU : ∀ u ∈ U, u ^ 2 = 1) (hcard : 2 < Nat.card H) : ¬ H ≤ U := by
  intro hle
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have hg2 : g ^ 2 = 1 := by
    apply Subtype.ext
    exact hU g (hle g.property)
  have hd := orderOf_dvd_of_pow_eq_one hg2
  rw [hg] at hd
  exact (not_le_of_gt hcard) (Nat.le_of_dvd (by decide : 0 < 2) hd)

theorem exists_preserving_tuple_detects_cyclic (U H : Subgroup A) [IsCyclic H]
    (hU : ∀ u ∈ U, u ^ 2 = 1) (hcard : 2 < Nat.card H)
    {n : ℕ} (hn : 0 < n) (η : Fin n → A →* ℂˣ) :
    ∃ η' : Fin n → A →* ℂˣ,
      (∀ i : Fin n, ∀ u ∈ U, η' i u = η i u) ∧
        ∃ i : Fin n, η' i ∉ annihilator H :=
  exists_preserving_tuple_detects U H (cyclic_not_le_of_two_lt_card U H hU hcard) hn η

end Feit.ConductorWidth

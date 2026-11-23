import Feit.E7OrderSixOriginalAllPairedR48

/-! Internal final union for the original two order-six families.
The nine-character premise is an intermediate result supplied by one of the
actual fixed-parent, faithful-parent or mixed-parent original callers. It is
not a cited background input. This module reuses the exact original 36+9
partition and adds no source applicability or exact quadratic-field claim. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalAll45R50
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open CyclicAutomorphismAmbient

theorem original_all45_of_single {N : Type} [Group N] [Fintype N]
    (zN : Subgroup.center N)
    (fixed : SignedSource N zN FactorFixedLabel component)
    (swapped : SignedSource N zN FactorSwappedLabel id)
    (hforms :
      (fixed.family.jdT = 1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card swapped.Fscalarˣ = 2 ^ (v + 1) * m ∧
        orderOf swapped.family.jdT = 2 ^ (v + 2)) ∨
      (swapped.family.jdT = 1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card fixed.Fscalarˣ = 2 ^ (v + 1) * m ∧
        orderOf fixed.family.jdT = 2 ^ (v + 2)))
    (hSingle : ∀ chi ∈ fixed.single,
      Nonempty (CyclotomicMatchedPairRealization N chi.realization
        chi.realization.automorphismStabilizer)) :
    Nat.card (fixed.series ∪ swapped.series : Set (Irr N)) = 45 ∧
      ∀ chi ∈ fixed.series ∪ swapped.series,
        Nonempty (CyclotomicMatchedPairRealization N chi.realization
          chi.realization.automorphismStabilizer) := by
  obtain ⟨h45,_,hpartition,_,_,hPaired⟩ := original_all36 zN fixed swapped hforms
  refine ⟨h45,?_⟩
  intro chi hchi
  rw [← hpartition] at hchi
  rcases hchi with hpair | hsingle
  · have hQ : Nonempty (CyclotomicMatchedPairRealization N chi.realization
        (characterStabilizer chi)) := by
      rcases hPaired chi hpair with ⟨_,hfixed⟩ | ⟨_,hswapped⟩
      · obtain ⟨_,Q,_⟩ := hfixed
        exact ⟨Q⟩
      · obtain ⟨_,Q,_⟩ := hswapped
        exact ⟨Q⟩
    have hs : characterStabilizer chi = chi.realization.automorphismStabilizer := by
      ext a
      change (∀ n, chi (a n) = chi n) ↔
        (∀ n, chi.realization.character (a n) = chi.realization.character n)
      rw [chi.realization_character]
    rw [hs] at hQ
    exact hQ
  · exact hSingle chi hsingle

set_option pp.maxSteps 20000 in
#check original_all45_of_single
end Feit.E7OrderSixOriginalAll45R50

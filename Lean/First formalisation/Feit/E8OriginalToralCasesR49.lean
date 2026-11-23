import Feit.E8SplitPrimeProperSupportR48
import Feit.HeckePrescribedSplittingInputR28

/-! Original E8 split-prime toral branch: exhaust the exceptional connected
centralizer components. The SAME actual centralizer has semisimple rank at
most eight. If it has full rank, the already pinned Bonnafe nonidentity list
applies; it contains no E8 and contains E7 only as E7+A1. Below full rank,
an E7 component fills rank seven, using the retained public finite-support
theorem. This reuses the R48 published-type proof variation and requires no
new root-lattice or root-group reconstruction. The component list must be
the SAME original connected centralizer, with its pinned canonical order.
-/
set_option Elab.async false
namespace Feit.E8OriginalToralCasesR49
open E8SplitPrimeCuspidalTypesR48 E8SplitPrimeCuspidalTypesR48.Component

private theorem member_rank_le (c : Component) (cs : List Component)
    (hc : c ∈ cs) : componentRank c ≤ semisimpleRank cs := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
      rcases List.mem_cons.mp hc with h | h
      · subst a
        simp only [semisimpleRank]
        omega
      · have hh := ih h
        simp only [semisimpleRank]
        omega

/-- For the SAME nonidentity original toral parameter, the exceptional
alternatives are precisely E7 and E7+A1. The generic alternative records
absence of both excluded types, not a supplied Hecke-field conclusion. -/
theorem original_toral_component_cases (components : List Component)
    (hbound : semisimpleRank components ≤ 8)
    (hBonnafe : semisimpleRank components = 8 →
      ∃ n, components = nonidentityComponents n) :
    (e7 ∉ components ∧ e8 ∉ components) ∨
      components = [e7] ∨ components = [e7, a1] := by
  classical
  by_cases h7 : e7 ∈ components
  · by_cases hfull : semisimpleRank components = 8
    · obtain ⟨n, rfl⟩ := hBonnafe hfull
      cases n <;> simp_all [nonidentityComponents]
    · have hproper : semisimpleRank components < 8 := by omega
      have hle := member_rank_le e7 components h7
      have hrank : componentRank e7 = semisimpleRank components := by
        simp only [componentRank] at hle ⊢
        omega
      exact Or.inr (Or.inl
        (E8SplitPrimeProperSupportR48.singleton_cuspidal_support e7 components
          (by trivial) hproper hrank ⟨e7, h7, le_rfl, le_rfl⟩))
  · by_cases h8 : e8 ∈ components
    · have hle := member_rank_le e8 components h8
      have hfull : semisimpleRank components = 8 := by
        simp only [componentRank] at hle
        omega
      obtain ⟨n, rfl⟩ := hBonnafe hfull
      cases n <;> simp [nonidentityComponents] at h8
    · exact Or.inl ⟨h7, h8⟩

/-- The nonidentity hypothesis is used through the exact published full-rank
list; E8 is excluded without assuming the desired parameter centrality. -/
theorem original_toral_no_e8 (components : List Component)
    (hbound : semisimpleRank components ≤ 8)
    (hBonnafe : semisimpleRank components = 8 →
      ∃ n, components = nonidentityComponents n) : e8 ∉ components := by
  rcases original_toral_component_cases components hbound hBonnafe with h | h | h
  · exact h.2
  · simp [h]
  · simp [h]

/-- Attach the SAME actual connected-centralizer Coxeter matrix to its
root-component list. The raw component identifications only send positive
E7/E8 component witnesses to their actual root labels; exclusion is derived. -/
theorem original_toral_coxeter_cases {S : Type*}
    (matrix : CoxeterMatrix S) (components : List Component)
    (hbound : semisimpleRank components ≤ 8)
    (hBonnafe : semisimpleRank components = 8 →
      ∃ n, components = nonidentityComponents n)
    (hE7 : (∃ i, HeckePrescribedSplittingInputR28.ComponentEmbedding
      (M := matrix) CoxeterMatrix.E₇ i) → e7 ∈ components)
    (hE8 : (∃ i, HeckePrescribedSplittingInputR28.ComponentEmbedding
      (M := matrix) CoxeterMatrix.E₈ i) → e8 ∈ components) :
    HeckePrescribedSplittingInputR28.NoExceptionalComponents matrix ∨
      components = [e7] ∨ components = [e7, a1] := by
  rcases original_toral_component_cases components hbound hBonnafe with h | h | h
  · exact Or.inl ⟨fun he => h.1 (hE7 he), fun he => h.2 (hE8 he)⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#check original_toral_component_cases
#check original_toral_no_e8
#check original_toral_coxeter_cases
end Feit.E8OriginalToralCasesR49

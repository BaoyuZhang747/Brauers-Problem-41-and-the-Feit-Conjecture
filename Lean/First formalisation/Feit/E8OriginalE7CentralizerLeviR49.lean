import Feit.E8OriginalCentralizerSupportR49

/-! The original root-E7 exceptional branch of E8 split-prime.
Here C is literally C_G(s), Z is its split connected centre, and the
candidate Levi is literally C_G(Z). Universal torus-centralizer and
root-datum formulas supply its generators, centre/rank identity and the
same root-component inclusion. The centre inclusion, rank seven and
C=C_G(Z) are deductions. The already checked proper-support theorem does
the root count and root-generation comparison; it is not reproved.
These are geometric point groups, not an identification with fixed points.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalE7CentralizerLeviR49
open E8SplitPrimeCuspidalTypesR48 E8SplitPrimeCuspidalTypesR48.Component
open E8OriginalCentralizerSupportR49

/-- The SAME connected root-E7 centralizer is its split Levi, and the
original parameter is central in that Levi. No desired centralizer/Levi
equality or rank-seven conclusion is an input. -/
theorem original_root_e7_centralizer_is_levi
    {G R : Type*} [Group G] [DecidableEq R]
    (s : G) (Z torus : Subgroup G)
    (centralizerRoots leviRoots : Finset R) (rootGroup : R → Subgroup G)
    (leviTypes : List Component) (dimZ centreRankLevi : ℕ)
    (hZcentral : Z ≤ Subgroup.centralizer
      (Subgroup.centralizer ({s} : Set G) : Set G))
    (hdimZ : dimZ = 1) (hZdim : dimZ ≤ centreRankLevi)
    (hLeviRank : centreRankLevi + semisimpleRank leviTypes = 8)
    (hembed : ∃ a ∈ leviTypes, componentRank e7 ≤ componentRank a ∧
      rootCount e7 ≤ rootCount a)
    (hsub : centralizerRoots ⊆ leviRoots)
    (hcentralizerCount : centralizerRoots.card = rootCount e7)
    (hleviCount : leviRoots.card = (leviTypes.map rootCount).sum)
    (hcentralizerGenerated : Subgroup.centralizer ({s} : Set G) =
      rootGenerated torus centralizerRoots rootGroup)
    (hleviGenerated : Subgroup.centralizer (Z : Set G) =
      rootGenerated torus leviRoots rootGroup) :
    leviTypes = [e7] ∧ centralizerRoots = leviRoots ∧
      Subgroup.centralizer ({s} : Set G) = Subgroup.centralizer (Z : Set G) ∧
      s ∈ Subgroup.centralizer (Z : Set G) ∧
      ∀ x ∈ Subgroup.centralizer (Z : Set G), x * s = s * x := by
  let C := Subgroup.centralizer ({s} : Set G)
  let L := Subgroup.centralizer (Z : Set G)
  have hCL : C ≤ L := Subgroup.le_centralizer_iff.mpr hZcentral
  have hsC : s ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hsL : s ∈ L := hCL hsC
  have hmember : ∀ (cs : List Component) (a : Component),
      a ∈ cs → componentRank a ≤ semisimpleRank cs := by
    intro cs a ha
    induction cs with
    | nil => simp at ha
    | cons b bs ih =>
      rcases List.mem_cons.mp ha with h | h
      · subst b
        simp only [semisimpleRank]
        omega
      · have hh := ih h
        simp only [semisimpleRank]
        omega
  have hrank : semisimpleRank leviTypes = 7 := by
    obtain ⟨a, ha, hle, _⟩ := hembed
    have hbound := hmember leviTypes a ha
    change 7 ≤ componentRank a at hle
    omega
  have hproper : semisimpleRank leviTypes < 8 := by omega
  have htypes : leviTypes = [e7] :=
    E8SplitPrimeProperSupportR48.singleton_cuspidal_support e7 leviTypes
      (by trivial) hproper (by simpa only [componentRank] using hrank.symm) hembed
  have hcentralizer : C = L ⊓ Subgroup.centralizer ({s} : Set G) := by
    exact (inf_eq_right.mpr hCL).symm
  have hresult := original_support_is_central C L torus (⟨s, hsL⟩ : L)
    centralizerRoots leviRoots rootGroup [e7] leviTypes
    (by simp [CuspidalComponent])
    (by simpa only [semisimpleRank, componentRank, Nat.add_zero] using hrank.symm)
    hproper (by intro c hc; have he := List.mem_singleton.mp hc; subst c; exact hembed)
    hsub (by simpa only [List.map_singleton, List.sum_singleton] using hcentralizerCount)
    hleviCount hcentralizerGenerated hleviGenerated hcentralizer
  refine ⟨htypes, hresult.2.1, hresult.2.2.1, hsL, ?_⟩
  intro x hx
  have hxC : x ∈ C := by rw [hresult.2.2.1]; exact hx
  exact Subgroup.mem_centralizer_singleton_iff.mp hxC

#check original_root_e7_centralizer_is_levi
end Feit.E8OriginalE7CentralizerLeviR49

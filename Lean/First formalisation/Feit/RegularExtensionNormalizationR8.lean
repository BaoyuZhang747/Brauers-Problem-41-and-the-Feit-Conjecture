import Feit.SubgroupActionRestrictionR8
import Feit.RegularSubgroupKernelR8

/-! Actual conjugation compatibility turns preservation in the regular
matrix action into normalization of the embedded regular subgroup. -/
noncomputable section
namespace Feit.RegularExtensionNormalizationR8
variable {G E : Type*} [Group G] [Group E]
  (j : G→*E) (a : E→*MulAut G) (L : Subgroup G)
  (hsquare : ∀x g,j (a x g)=x*j g*x⁻¹)

include hsquare in
theorem normalizes (x : E) (hx : x∈SubgroupActionRestrictionR8.preserves a L) :
    x∈Subgroup.normalizer (L.map j : Set E) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨a x g,(hx g).mpr hg,hsquare x g⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨a x⁻¹ g,((SubgroupActionRestrictionR8.preserves a L).inv_mem hx g).mpr hg,?_⟩
    rw [hsquare,he]
    group

include hsquare in
theorem subgroup_normalizes (K : Subgroup E)
    (hK : K≤SubgroupActionRestrictionR8.preserves a L) :
    K≤Subgroup.normalizer (L.map j : Set E) :=
  fun _ hx=>normalizes j a L hsquare _ (hK hx)

end Feit.RegularExtensionNormalizationR8

import Feit.E6ProperLeviRouteSupplementR43
import Feit.E6ProperLeviFixedModelBridgeR43

/-! Put the corrected E6 route supplement into the literal subgroup
coordinates consumed by the matched-pair construction. The full ambient
centralizer may be nontrivial. Its inclusion in the selected pair
stabilizer, together with the route-specific correction, derives the
normal/intersection/properness and factor clauses INSIDE the actual
character stabilizer A. No supplement or MatchedPairGeometry is assumed.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6ProperLeviActorGeometryR43
open E6ProperLeviRouteSupplementR43 CoprimeMultiplicitySourceGeometryR2

variable {G E : Type*} [Group G] [Group E]
  (N A L P : Subgroup G) [N.Normal] (q : G →* E)

theorem literal_actor_geometry
    (hNA : N ≤ A) (hLP : L ≤ P) (hker : q.ker ≤ N ⊔ L)
    (hlift : ∀ a ∈ A, ∃ delta ∈ P, q delta = q a)
    (hintersection : N ⊓ P = L) (hproper : L < N)
    (hCP : Subgroup.centralizer (N : Set G) ≤ P) :
    (N.subgroupOf A) ⊔ (P.subgroupOf A) = ⊤ ∧
      (N.subgroupOf A) ⊓ (P.subgroupOf A) = L.subgroupOf A ∧
      MatchedPairGeometry (N.subgroupOf A) (P.subgroupOf A) := by
  have hcover : (N.subgroupOf A) ⊔ (P.subgroupOf A) = ⊤ := by
    apply top_unique
    intro a ha
    obtain ⟨n, b, he⟩ := corrected_pair_factor N A L P q hNA hLP hker hlift a
    let nA : A := ⟨n.val, hNA n.property⟩
    let bA : A := ⟨b.val, b.property.1⟩
    have heA : a = nA * bA := by
      apply Subtype.ext
      exact he
    rw [heA]
    exact ((N.subgroupOf A) ⊔ (P.subgroupOf A)).mul_mem
      ((show N.subgroupOf A ≤ (N.subgroupOf A) ⊔ (P.subgroupOf A) from le_sup_left)
        n.property)
      ((show P.subgroupOf A ≤ (N.subgroupOf A) ⊔ (P.subgroupOf A) from le_sup_right)
        b.property.2)
  have hinter : (N.subgroupOf A) ⊓ (P.subgroupOf A) = L.subgroupOf A := by
    ext a
    change (a.val ∈ N ∧ a.val ∈ P) ↔ a.val ∈ L
    change a.val ∈ N ⊓ P ↔ a.val ∈ L
    rw [hintersection]
  have hstrict : (N.subgroupOf A) ⊓ (P.subgroupOf A) < N.subgroupOf A := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro heq
    have hNL : N ≤ L := by
      intro n hn
      have hnA : (⟨n, hNA hn⟩ : A) ∈ (N.subgroupOf A) ⊓ (P.subgroupOf A) := by
        rw [heq]
        exact hn
      rw [hinter] at hnA
      exact hnA
    exact (ne_of_lt hproper) (le_antisymm (le_of_lt hproper) hNL)
  have hC : Subgroup.centralizer (N.subgroupOf A : Set A) ≤ P.subgroupOf A := by
    intro c hc
    apply hCP
    intro n hn
    have he := hc (⟨n, hNA hn⟩ : A) hn
    exact congrArg Subtype.val he
  exact ⟨hcover, hinter, geometry (N.subgroupOf A) (P.subgroupOf A) hcover hC hstrict⟩

end Feit.E6ProperLeviActorGeometryR43

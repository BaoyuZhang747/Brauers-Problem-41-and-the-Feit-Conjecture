import Feit.RegularExtensionCharacterStabilizersR8

/-! The route-specific supplement deduction in E6 O3/O7/O10.
The selected field/graph words need only stabilize the chosen Levi/series
pair. They need not themselves fix chi. Membership in the chi stabilizer
is obtained AFTER correcting an actual element of that stabilizer by an
inner element. This is the mandatory e31fd7 clarification.

The initial minimal Levi and the constructed positive-fixed-torus/anti-line
Levis require their own q-image hypotheses. Full-centralizer containment
alone is not used as a universal pair-stability statement. -/

noncomputable section
set_option Elab.async false
namespace Feit.E6ProperLeviRouteSupplementR43

variable {G E : Type*} [Group G] [Group E]
  (N A L P : Subgroup G) [N.Normal] (q : G →* E)

/-- Correct an actual chi-stabilizer element by N, using a pair-stabilizing
word with the same outer image. The word is deliberately not assumed in A. -/
theorem corrected_pair_factor
    (hNA : N ≤ A) (hLP : L ≤ P) (hker : q.ker ≤ N ⊔ L)
    (hlift : ∀ a ∈ A, ∃ delta ∈ P, q delta = q a)
    (a : A) :
    ∃ (n : N) (b : (A ⊓ P : Subgroup G)), a.val = n.val * b.val := by
  obtain ⟨delta, hdelta, hq⟩ := hlift a.val a.property
  have hk : a.val * delta⁻¹ ∈ q.ker := by
    change q (a.val * delta⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  obtain ⟨n, hn, l, hl, hnl⟩ := Subgroup.mem_sup_of_normal_left.mp (hker hk)
  let b := n⁻¹ * a.val
  have hbA : b ∈ A := A.mul_mem (A.inv_mem (hNA hn)) a.property
  have he : b = l * delta := by
    dsimp only [b]
    calc
      n⁻¹ * a.val = n⁻¹ * ((a.val * delta⁻¹) * delta) := by simp
      _ = n⁻¹ * ((n * l) * delta) := by rw [hnl]
      _ = l * delta := by simp only [mul_assoc, inv_mul_cancel_left]
  have hbP : b ∈ P := by
    rw [he]
    exact P.mul_mem (hLP hl) hdelta
  refine ⟨⟨n, hn⟩, ⟨b, hbA, hbP⟩, ?_⟩
  change a.val = n * (n⁻¹ * a.val)
  simp

/-- The literal selected-pair stabilizer supplies the supplement INSIDE A.
The separate intersection input records the full-centralizer argument. -/
theorem supplement_and_intersection
    (hNA : N ≤ A) (hLP : L ≤ P) (hker : q.ker ≤ N ⊔ L)
    (hlift : ∀ a ∈ A, ∃ delta ∈ P, q delta = q a)
    (hintersection : N ⊓ P = L) :
    A = N ⊔ (A ⊓ P) ∧ N ⊓ (A ⊓ P) = L := by
  constructor
  · apply le_antisymm
    · intro a ha
      obtain ⟨n, b, he⟩ := corrected_pair_factor N A L P q hNA hLP hker hlift ⟨a, ha⟩
      change a = n.val * b.val at he
      rw [he]
      exact (N ⊔ (A ⊓ P)).mul_mem
        ((show N ≤ N ⊔ (A ⊓ P) from le_sup_left) n.property)
        ((show A ⊓ P ≤ N ⊔ (A ⊓ P) from le_sup_right) b.property)
    · exact sup_le hNA inf_le_left
  · rw [← inf_assoc, inf_eq_left.mpr hNA, hintersection]

end Feit.E6ProperLeviRouteSupplementR43

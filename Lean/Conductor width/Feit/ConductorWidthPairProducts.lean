import Feit.ConductorWidthBasic

/-! Inverse pairing for the products of central linear characters.
These identities are used in determinant normalization; all group and
parity hypotheses remain explicit until their actual application. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.ConductorWidth

theorem product_all_eq_involution {A : Type*} [CommGroup A] [Fintype A]
    (k : A) (hk : k⁻¹ = k)
    (hfixed : ∀ a : A, a⁻¹ = a → a = 1 ∨ a = k) :
    ∏ a : A, a = k := by
  classical
  have he : ∏ a ∈ (Finset.univ : Finset A).erase k, a = 1 := by
    refine Finset.prod_involution (fun a _ => a⁻¹) ?_ ?_ ?_ ?_
    · intro a _
      exact mul_inv_cancel a
    · intro a ha ha1 hinv
      rcases hfixed a hinv with h | h
      · exact ha1 h
      · exact (Finset.mem_erase.mp ha).1 h
    · intro a ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ (a⁻¹)⟩
      intro hi
      have hh := congrArg Inv.inv hi
      simp only [inv_inv, hk] at hh
      exact (Finset.mem_erase.mp ha).1 hh
    · intro a _
      exact inv_inv a
  have h := Finset.prod_erase_mul Finset.univ (fun a : A => a) (Finset.mem_univ k)
  simpa only [he, one_mul] using h.symm

theorem product_nontrivial_parity_eq_one {A B : Type*} [CommGroup A] [Fintype A]
    [Group B] (e : A →* B) (k : A) (hek : e k = 1)
    (hfixed : ∀ a : A, a⁻¹ = a → a = 1 ∨ a = k) :
    ∏ a ∈ (Finset.univ : Finset A).filter (fun a => e a ≠ 1), a = 1 := by
  classical
  refine Finset.prod_involution (fun a _ => a⁻¹) ?_ ?_ ?_ ?_
  · intro a _
    exact mul_inv_cancel a
  · intro a ha _ hinv
    have h := (Finset.mem_filter.mp ha).2
    rcases hfixed a hinv with rfl | rfl
    · exact h (map_one e)
    · exact h hek
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ (a⁻¹), ?_⟩
    intro h
    apply (Finset.mem_filter.mp ha).2
    have hi := congrArg Inv.inv h
    simpa only [map_inv, inv_inv, inv_one] using hi
  · intro a _
    exact inv_inv a

end Feit.ConductorWidth

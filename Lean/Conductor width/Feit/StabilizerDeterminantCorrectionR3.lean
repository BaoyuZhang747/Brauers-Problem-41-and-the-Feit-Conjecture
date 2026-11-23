import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Correcting an actual transporter by an actual stabilizer element.
The action and homomorphism are arbitrary genuine group data. Stabilizer
image hypotheses are explicit; no geometric orbit or Lang premise is
constructed by this general correction lemma. -/

namespace Feit.StabilizerDeterminantCorrectionR3

variable {G A X : Type*} [Group G] [Group A] [MulAction G X]
    (δ : G →* A)

/-- An inverse determinant in the stabilizer image gives an explicit
right correction that leaves the transported point unchanged. -/
theorem exists_stabilizer_correction (x : X) (g : G)
    (himage : (δ g)⁻¹ ∈ (δ.comp (MulAction.stabilizer G x).subtype).range) :
    ∃ s : MulAction.stabilizer G x,
      δ (g * (s : G)) = 1 ∧ (g * (s : G)) • x = g • x := by
  obtain ⟨s, hs⟩ := himage
  refine ⟨s, ?_, ?_⟩
  · rw [map_mul]
    change δ g * (δ.comp (MulAction.stabilizer G x).subtype) s = 1
    rw [hs, mul_inv_cancel]
  · rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.property]

theorem exists_correction_of_surjective (x : X)
    (hsurj : Function.Surjective (δ.comp (MulAction.stabilizer G x).subtype)) (g : G) :
    ∃ s : MulAction.stabilizer G x,
      δ (g * (s : G)) = 1 ∧ (g * (s : G)) • x = g • x :=
  exists_stabilizer_correction δ x g (hsurj (δ g)⁻¹)

/-- A specified transporter can be replaced by an actual element of the
kernel, using a proved surjective stabilizer image. -/
theorem exists_kernel_transporter (x y : X)
    (hsurj : Function.Surjective (δ.comp (MulAction.stabilizer G x).subtype))
    (g : G) (hg : g • x = y) :
    ∃ n : δ.ker, (n : G) • x = y := by
  obtain ⟨s, hδ, hs⟩ := exists_correction_of_surjective δ x hsurj g
  exact ⟨⟨g * (s : G), hδ⟩, hs.trans hg⟩

/-- Transporter existence is equivalent after the actual stabilizer
surjectivity has been established; it is not an assumed geometric orbit theorem. -/
theorem transporter_exists_iff_kernel (x y : X)
    (hsurj : Function.Surjective (δ.comp (MulAction.stabilizer G x).subtype)) :
    (∃ g : G, g • x = y) ↔ ∃ n : δ.ker, (n : G) • x = y := by
  constructor
  · rintro ⟨g, hg⟩
    exact exists_kernel_transporter δ x y hsurj g hg
  · rintro ⟨n, hn⟩
    exact ⟨n, hn⟩

/-- Surjectivity from any actual subgroup fixing x suffices. This adapter
can use a concretely parametrized matrix centralizer without identifying it
with the whole abstract stabilizer first. -/
theorem exists_kernel_transporter_of_fixing_subgroup (H : Subgroup G) (x y : X)
    (hfix : ∀ h : H, (h : G) • x = x)
    (hsurj : Function.Surjective (δ.comp H.subtype)) (g : G) (hg : g • x = y) :
    ∃ n : δ.ker, (n : G) • x = y := by
  obtain ⟨h, hh⟩ := hsurj (δ g)⁻¹
  have hδ : δ (g * (h : G)) = 1 := by
    rw [map_mul]
    change δ g * (δ.comp H.subtype) h = 1
    rw [hh, mul_inv_cancel]
  refine ⟨⟨g * (h : G), hδ⟩, ?_⟩
  rw [mul_smul, hfix h, hg]

end Feit.StabilizerDeterminantCorrectionR3

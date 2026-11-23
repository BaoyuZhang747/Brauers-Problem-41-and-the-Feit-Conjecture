import Feit.E8A4OriginalAmbientQuotientR57
import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.OrderOfElement

/-! Extend equality of character actions from the SAME original lattice.
The original ambient cokernel has order five. Integral character pairing
cancels that index, so agreement on L determines the action on WeightPair.
No algebraic torus identification or finite-form classification is assumed
or constructed here; those remain the original application inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalCharacterActionExtensionR57
open TypeADiagonalLatticesR8 TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open E8A4OriginalAmbientQuotientR57

private theorem character_five_cancel {x y : Character (Fin 5)}
    (h : (5 : ℕ) • x = 5 • y) : x = y := by
  apply pairing_injective (Fin 5) (0 : Fin 5)
  ext c
  apply nsmul_right_injective (M := ℤ) (n := 5) (by decide)
  have hc := congrArg (fun z => pairing (Fin 5) z c) h
  simpa only [map_nsmul, AddMonoidHom.nsmul_apply] using hc

/-- The index-five cokernel places five times every character in the
given original self-dual lattice, in either glue orientation. -/
theorem original_five_smul_mem (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair,
      x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    (x : WeightPair) : (5 : ℕ) • x ∈ L := by
  have h := L.nsmul_index_mem x
  change Nat.card (WeightPair ⧸ L) • x ∈ L at h
  rw [original_ambient_quotient_card L hroot hself] at h
  exact h

/-- Character actions agreeing on the SAME original L agree on its
ambient pair of weight lattices. The torus-square application supplies
this restriction equality without choosing another cover or torus. -/
theorem original_character_map_ext (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair,
      x ∈ L ↔ ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    (F G : WeightPair →+ WeightPair)
    (hres : ∀ x : L, F x.val = G x.val) : F = G := by
  apply AddMonoidHom.ext
  intro x
  have hx := original_five_smul_mem L hroot hself x
  have h5 : (5 : ℕ) • F x = 5 • G x := by
    simpa only [map_nsmul] using hres ⟨5 • x, hx⟩
  apply Prod.ext
  · exact character_five_cancel (congrArg (fun z : WeightPair => z.1) h5)
  · exact character_five_cancel (congrArg (fun z : WeightPair => z.2) h5)

end Feit.E8OriginalCharacterActionExtensionR57

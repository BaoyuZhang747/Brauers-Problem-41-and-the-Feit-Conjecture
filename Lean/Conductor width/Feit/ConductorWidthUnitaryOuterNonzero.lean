import Feit.ConductorWidthOuterNonzero
import Feit.ConductorWidthUnitaryOuterBase

/-! Nonvanishing on the odd coset of the original matrix-group graph
extension. The index-two assertion is proved from its actual parity
quotient. No character-field or nonvanishing assumption is supplied. -/

noncomputable section
namespace Feit.ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem parity_kernel_index : (parity q).ker.index = 2 := by
  change Nat.card (Outer q ⧸ (parity q).ker) = 2
  rw [Nat.card_congr (parityQuotient q).toEquiv]
  change Nat.card (ZMod 2) = 2
  simp

theorem exists_nonzero_odd_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Outer q) V)
    (hρ : Representation.IsIrreducible (ρ.comp (parity q).ker.subtype)) :
    ∃ g : Outer q, parity q g ≠ 1 ∧ ρ.character g ≠ 0 := by
  obtain ⟨g, hg, hv⟩ := ConductorWidth.exists_nonzero_outside_of_restriction_irreducible
    (parity q).ker (parity_kernel_index q) ρ hρ
  exact ⟨g, hg, hv⟩

end Feit.ConductorWidthUnitary

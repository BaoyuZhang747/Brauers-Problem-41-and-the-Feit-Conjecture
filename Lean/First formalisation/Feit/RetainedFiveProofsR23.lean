import Mathlib.Logic.Basic

/-! A proof-only selector with opaque propositions. The final selected proof
depends on the first proof, and the discarded tail keeps both of its dependent
proof binders. No geometric carrier or data-valued choice occurs here. -/
namespace Feit.RetainedFiveProofsR23

/-- Five proofs, with the last proposition allowed to depend on the first proof. -/
structure FiveProofs (P A B C : Prop) (S : P → Prop) : Prop where
  rays : P
  supported : A
  corrected : B
  action : C
  generator : S rays

/-- Select exactly the retained five proofs from the original conjunction shape. -/
theorem select {P L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 : Prop}
    {T : Sort*} {E C F : T → Prop} {Hm Hp U0 : Prop}
    {U1 : Hm → Hp → Prop} {U2 S : P → Prop}
    (h : ∃ hr : P,
      L0 ∧ L1 ∧ L2 ∧ L3 ∧ L4 ∧ L5 ∧ L6 ∧ L7 ∧ L8 ∧ L9 ∧ L10 ∧
      (∀ i, E i ∧ C i ∧ F i) ∧
      ∃ hm : Hm, ∃ hp : Hp, U0 ∧ U1 hm hp ∧ U2 hr ∧ S hr) :
    FiveProofs P L6 L9 (∀ i, C i) S := by
  obtain ⟨hr, h⟩ := h
  obtain ⟨hm, hp, htail⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hr, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    fun i => (h.2.2.2.2.2.2.2.2.2.2.2.1 i).2.1, htail.2.2.2⟩

end Feit.RetainedFiveProofsR23

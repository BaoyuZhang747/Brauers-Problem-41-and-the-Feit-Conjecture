import Feit.ConductorWidthFieldModel
import Feit.ConductorWidthFieldInduced

/-! The inducing subgroup is literally cyclic of order c, identified by
the original semidirect-product embedding of the actual roots of unity. -/

noncomputable section
namespace Feit.ConductorWidth
namespace FieldOrbit
variable {N H : Type*} [Group N] [Group H] (a : H →* MulAut N)

def baseEquiv : N ≃* base a where
  toFun := baseElement a
  invFun n := n.val.left
  left_inv _ := rfl
  right_inv n := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact (base_right a n).symm
  map_mul' n m := by
    apply Subtype.ext
    exact (SemidirectProduct.inl : N →* Extension a).map_mul n m

end FieldOrbit
namespace FieldModel
variable (c : ℕ) [NeZero c] (H : Subgroup (Galois c))

theorem base_cyclic : IsCyclic (FieldOrbit.base (action c H)) :=
  isCyclic_of_surjective (FieldOrbit.baseEquiv (action c H)).toMonoidHom
    (FieldOrbit.baseEquiv (action c H)).surjective

theorem base_card : Nat.card (FieldOrbit.base (action c H)) = c :=
  (Nat.card_congr (FieldOrbit.baseEquiv (action c H)).toEquiv).symm.trans (cyclic_card c)

theorem induced_cyclic_faithful_line :
    ∃ B : Subgroup (Group c H), IsCyclic B ∧ Nat.card B = c ∧
      ∃ ψ : OrdinaryIrreducibleCharacter B, ψ.degree = 1 ∧
        Function.Injective ψ.character ∧
        (ordinary c H).character = inducedCharacterFunction B ψ.character := by
  letI := Fintype.ofFinite H
  refine ⟨FieldOrbit.base (action c H), base_cyclic c H, base_card c H, ?_⟩
  rw [ordinary_character]
  exact FieldOrbit.character_induced_faithful_line (action c H) (line c) (line_faithful c)

end FieldModel
end Feit.ConductorWidth

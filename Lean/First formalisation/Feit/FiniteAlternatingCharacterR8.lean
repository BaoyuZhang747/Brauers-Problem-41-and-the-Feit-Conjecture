import Feit.OrdinaryVirtualExpansionR2
import Feit.VirtualInflation

/-! Literal finite alternating traces of actual representations are virtual
characters. If the degreewise representations come from a genuine quotient
action, the alternating virtual character is its actual inflation. This uses
no inference from virtual degree or trace values on kernel elements. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteAlternatingCharacterR8
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
  (d : ℕ → ℕ) (R : ∀ i, Representation ℂ G (Fin (d i) → ℂ)) (last : ℕ)

def virtualCharacter : VirtualCharacter G :=
  ∑ i ∈ Finset.range (last+1), ((-1:ℤ)^i) • OrdinaryVirtualExpansionR2.character (R i)

def trace (g : G) : ℂ :=
  ∑ i ∈ Finset.range (last+1), ((-1:ℂ)^i) * (R i).character g

theorem character_values (g : G) :
    VirtualCharacter.character (virtualCharacter d R last) g = trace d R last g := by
  unfold virtualCharacter
  change VirtualCharacter.characterAddHom (∑ i ∈ Finset.range (last+1),
    ((-1:ℤ)^i) • OrdinaryVirtualExpansionR2.character (R i)) g = _
  simp only [map_sum, Finset.sum_apply, VirtualCharacter.characterAddHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, VirtualCharacter.character_zsmul,
    OrdinaryVirtualExpansionR2.character_values, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, trace]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]

theorem exists_virtual_character :
    ∃ v : VirtualCharacter G, VirtualCharacter.character v=trace d R last :=
  ⟨virtualCharacter d R last,funext (character_values d R last)⟩

theorem inflation (π : G →* H) (hπ : Function.Surjective π)
    (S : ∀ i, Representation ℂ H (Fin (d i) → ℂ))
    (hR : ∀ i, R i=(S i).comp π) :
    VirtualCharacter.inflate π hπ (virtualCharacter d S last)=virtualCharacter d R last := by
  apply VirtualCharacter.character_injective
  funext g
  rw [VirtualCharacter.character_inflate, character_values, character_values]
  unfold trace
  apply Finset.sum_congr rfl
  intro i hi
  rw [hR i]
  rfl

theorem exists_quotient_virtual (π : G →* H) (hπ : Function.Surjective π)
    (S : ∀ i, Representation ℂ H (Fin (d i) → ℂ))
    (hR : ∀ i, R i=(S i).comp π) :
    ∃ v : VirtualCharacter H,
      VirtualCharacter.inflate π hπ v=virtualCharacter d R last :=
  ⟨virtualCharacter d S last,inflation d R last π hπ S hR⟩
end Feit.FiniteAlternatingCharacterR8

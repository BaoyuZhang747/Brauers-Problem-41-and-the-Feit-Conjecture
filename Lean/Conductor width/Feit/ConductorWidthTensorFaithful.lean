import Feit.ConductorWidthTensorKernel
import Feit.FiniteTensorDecomposition
import Feit.SimpleProductAutomorphisms

/-! # Faithfulness of the actual finite external tensor character

This is the faithful tensor step of the primitive construction. The
finite coordinate tensors are the existing concrete representations.
Nonabelian simplicity is used only to establish trivial centers; the
tensor-faithfulness theorem itself is stated for centerless factors.
-/

noncomputable section
namespace Feit.ConductorWidth

open scoped TensorProduct

theorem ordinary_externalTensor_injective
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (hχ : Function.Injective χ.representation) (hψ : Function.Injective ψ.representation)
    (hG : Subgroup.center G = ⊥) (hH : Subgroup.center H = ⊥) :
    Function.Injective (χ.externalTensor ψ).representation := by
  letI : Nonempty (Fin χ.dimension) := ⟨⟨0, χ.degree_pos⟩⟩
  letI : Nonempty (Fin ψ.dimension) := ⟨⟨0, ψ.degree_pos⟩⟩
  have hfaith := externalTensor_injective_of_centerless χ.representation ψ.representation hχ hψ hG hH
  change Function.Injective (coordinateRepresentation (Feit.externalTensor χ.representation ψ.representation))
  exact ((Module.finBasis ℂ ((Fin χ.dimension → ℂ) ⊗[ℂ] (Fin ψ.dimension → ℂ))).equivFun.conjAlgEquiv ℂ).injective.comp hfaith

theorem center_pi_eq_bot {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (h : ∀ i, Subgroup.center (G i) = ⊥) : Subgroup.center (∀ i, G i) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  rw [Subgroup.center_pi] at hg
  funext i
  have hi := hg i (Set.mem_univ i)
  change g i ∈ Subgroup.center (G i) at hi
  rw [h i] at hi
  exact hi

universe u

theorem finExternalTensor_injective_of_centerless :
    ∀ (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
      (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)),
      (∀ i, Subgroup.center (G i) = ⊥) →
      (∀ i, Function.Injective (χ i).representation) →
      Function.Injective (finExternalTensor n G χ).representation := by
  intro n
  induction n with
  | zero =>
    intro G _ _ χ hc hf
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro G _ _ χ hc hf
    have ht := ordinary_externalTensor_injective (χ 0)
      (finExternalTensor n (fun i => G i.succ) (fun i => χ i.succ))
      (hf 0) (ih (fun i => G i.succ) (fun i => χ i.succ) (fun i => hc i.succ) (fun i => hf i.succ))
      (hc 0) (center_pi_eq_bot (fun i : Fin n => G i.succ) (fun i => hc i.succ))
    exact ht.comp (finProductSplit G).injective

theorem finExternalTensor_injective_of_nonabelian_simple
    (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, IsSimpleGroup (G i)] (χ : ∀ i, OrdinaryIrreducibleCharacter (G i))
    (hna : ∀ i, ∃ x y : G i, x * y ≠ y * x)
    (hfaithful : ∀ i, Function.Injective (χ i).representation) :
    Function.Injective (finExternalTensor n G χ).representation :=
  finExternalTensor_injective_of_centerless n G χ
    (fun i => SimpleProductAutomorphisms.center_eq_bot (hna i)) hfaithful

end Feit.ConductorWidth

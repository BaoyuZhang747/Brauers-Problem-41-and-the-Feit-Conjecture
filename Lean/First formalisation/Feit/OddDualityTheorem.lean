import Feit.OddDualityAssembly
import Feit.CyclicIrreducibleExtension
import Feit.CyclicExtensionTorsor

/-!
# The odd-duality extension lemma

This assembles `exc:odd-duality` for actual irreducible character functions.
Cyclic extension existence and the unique quotient twist are proved inputs
from this project, not assumed premises. The sole explicit published background
parameter is Brauer cyclotomic realization, used to construct coefficient actions.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

theorem odd_duality [IsCyclic (A ⧸ N)] (hodd : Odd (Nat.card (A ⧸ N)))
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (hquot : ∀ a : A, QuotientGroup.mk' N (j a) = QuotientGroup.mk' N a) :
    ∃ X : CharacterExtensions N θ,
      (∀ a : A, X (j a) = star (X a)) ∧ X.val.field = θ.field ∧
      ∀ Y : CharacterExtensions N θ, (∀ a : A, Y (j a) = star (Y a)) → Y = X :=
  odd_duality_of_extension_torsor N θ hodd h j hj hθ hquot
    (CyclicIrreducibleExtension.nonempty_characterExtensions N θ hinv)
    (existsUnique_twist N θ)

/-- Pullback by j and by j inverse give equivalent duality equations. -/
theorem duality_orientation_iff (j : MulAut A) (f : A → ℂ) :
    (∀ a, f (j a) = star (f a)) ↔ ∀ a, f (j.symm a) = star (f a) := by
  constructor
  · intro hf a
    have h := congrArg star (hf (j.symm a))
    simpa using h.symm
  · intro hf a
    have h := congrArg star (hf (j a))
    simpa using h.symm

theorem unique_real_extension [IsCyclic (A ⧸ N)] (hodd : Odd (Nat.card (A ⧸ N)))
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (hreal : ∀ n : N, star (θ n) = θ n) :
    ∃ X : CharacterExtensions N θ,
      (∀ a : A, star (X a) = X a) ∧ X.val.field = θ.field ∧
      ∀ Y : CharacterExtensions N θ, (∀ a : A, star (Y a) = Y a) → Y = X := by
  have hmap : N.map (MulEquiv.refl A).toMonoidHom = N := by simp
  obtain ⟨X, hx, hfield, hu⟩ := odd_duality N θ hodd h hinv (MulEquiv.refl A) hmap
    (fun n => by
      have hn : subgroupAut N (MulEquiv.refl A) hmap n = n := Subtype.ext rfl
      rw [hn]
      exact (hreal n).symm) (fun a => rfl)
  refine ⟨X, fun a => (hx a).symm, hfield, ?_⟩
  intro Y hY
  exact hu Y (fun a => (hY a).symm)

end Feit.CharacterExtensions

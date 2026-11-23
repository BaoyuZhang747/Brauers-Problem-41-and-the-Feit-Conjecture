import Feit.IrreducibleRestrictionCosetNormR12
import Feit.CosetConjugacyAverageR12
import Feit.CyclicExtensionTorsor

/-! The norm clause of lit:cubic-coset-norm on the original finite group,
normal subgroup, irreducible character and every coset.  The restriction
is literally an irreducible character; no norm formula is an input. -/

noncomputable section
open scoped BigOperators Classical

namespace Feit.CubicCosetNormR12
open CosetConjugacyAverageR12

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (X : Irr A) (hX : ∃ θ : Irr N, ∀ n : N, X n.val = θ n) (g : A)

local instance : Fintype N := Fintype.ofFinite _
local instance : Fintype (Coset N g) := Fintype.ofFinite _
local instance : Fintype (MulAction.orbitRel.Quotient N (Coset N g)) := Fintype.ofFinite _

include hX in
theorem sum_on_normal_parameters :
    (Nat.card N : ℂ)⁻¹ * ∑ n : N, X (n.val * g) * star (X (n.val * g)) = 1 := by
  obtain ⟨θ, hθ⟩ := hX
  letI : Representation.IsIrreducible (X.realization.representation.comp N.subtype) :=
    CharacterExtensions.realization_restriction_irreducible N θ ⟨X, hθ⟩
  have h := IrreducibleRestrictionCosetNormR12.coset_norm_sum N
    X.realization.representation g
  change (Nat.card N : ℂ)⁻¹ * ∑ n : N,
    X.realization.character (n.val * g) * star (X.realization.character (n.val * g)) = 1 at h
  simpa only [Irr.realization_character] using h

include hX in
theorem sum_on_coset :
    (Nat.card N : ℂ)⁻¹ * ∑ x : Coset N g, X x.val * star (X x.val) = 1 := by
  rw [← (cosetEquiv N g).sum_comp (fun x : Coset N g => X x.val * star (X x.val))]
  exact sum_on_normal_parameters N X hX g

include hX in
theorem sum_on_classes :
    (∑ q : MulAction.orbitRel.Quotient N (Coset N g),
      X q.out.val * star (X q.out.val) / (Nat.card (centralizer N q.out.val) : ℂ)) = 1 := by
  have h := class_average N g (fun x => X x * star (X x))
    (by intro n x; simp only [Irr.apply_conj])
  exact h.symm.trans (sum_on_normal_parameters N X hX g)

end Feit.CubicCosetNormR12

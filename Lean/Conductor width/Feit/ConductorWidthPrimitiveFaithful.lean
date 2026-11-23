import Feit.PrimitiveConvention
import Mathlib.GroupTheory.Commutator.Basic

/-! The faithful-extension deduction in manuscript Lemma 3.2.
The proof uses the actual representation kernel and literal normal subgroup;
there is no character-faithfulness or structural-reference oracle. -/

noncomputable section
namespace Feit.ConductorWidth

theorem injective_of_normal_restriction_of_centralizer
    {G M : Type*} [Group G] [Monoid M] (N : Subgroup G) [N.Normal]
    (f : G →* M) (hf : Function.Injective (f.comp N.subtype))
    (hc : Subgroup.centralizer (N : Set G) = ⊥) : Function.Injective f := by
  have hi : f.ker ⊓ N = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g hg
    have hn : (⟨g, hg.2⟩ : N) = 1 := hf (by
      change f g = f 1
      rw [map_one]
      exact hg.1)
    exact congrArg Subtype.val hn
  have hcomm : ⁅f.ker, N⁆ = ⊥ := by
    apply le_antisymm _ bot_le
    exact (Subgroup.commutator_le_inf _ _).trans hi.le
  have hker : f.ker ≤ Subgroup.centralizer (N : Set G) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
  rw [hc] at hker
  exact f.ker_eq_bot_iff.mp (le_antisymm hker bot_le)

theorem representation_injective_of_equiv
    {K G V W : Type*} [CommRing K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (e : Representation.Equiv ρ σ) (hρ : Function.Injective ρ) :
    Function.Injective σ := by
  intro g h heq
  apply hρ
  apply LinearMap.ext
  intro v
  apply e.toLinearEquiv.injective
  change e.toIntertwiningMap (ρ g v) = e.toIntertwiningMap (ρ h v)
  rw [e.toIntertwiningMap.isIntertwining, e.toIntertwiningMap.isIntertwining, heq]

/-- A faithful irreducible on N has faithful extensions whenever C_G(N)=1. -/
theorem faithful_extension_of_trivial_centralizer
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) (χ : OrdinaryIrreducibleCharacter G)
    (hθ : Function.Injective θ.representation)
    (hext : ∀ n : N, χ.character (n : G) = θ.character n)
    (hc : Subgroup.centralizer (N : Set G) = ⊥) :
    Function.Injective χ.representation := by
  letI := θ.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    θ.representation (χ.representation.comp N.subtype) (funext (fun n => (hext n).symm))
  exact injective_of_normal_restriction_of_centralizer N χ.representation
    (representation_injective_of_equiv e hθ) hc

end Feit.ConductorWidth

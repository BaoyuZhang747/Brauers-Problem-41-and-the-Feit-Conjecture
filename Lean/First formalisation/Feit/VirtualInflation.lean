import Feit.VirtualDeterminantGalois
import Feit.CharacterTransport

/-! Actual inflation of integral virtual characters along a surjective homomorphism. -/

noncomputable section
namespace Feit
namespace VirtualCharacter

variable {G H : Type*} [Group G] [Group H]

def inflateIrr (π : G →* H) (hπ : Function.Surjective π) (χ : Irr H) : Irr G :=
  Irr.ofOrdinary (χ.realization.pullback π hπ)

@[simp] theorem inflateIrr_apply (π : G →* H) (hπ : Function.Surjective π)
    (χ : Irr H) (g : G) : inflateIrr π hπ χ g = χ (π g) := by
  change χ.realization.character (π g) = _
  exact congrFun χ.realization_character (π g)

def inflate (π : G →* H) (hπ : Function.Surjective π) (β : VirtualCharacter H) :
    VirtualCharacter G := β.mapDomain (inflateIrr π hπ)

@[simp] theorem inflate_zero (π : G →* H) (hπ : Function.Surjective π) :
    inflate π hπ 0 = 0 := by simp [inflate]

@[simp] theorem inflate_single (π : G →* H) (hπ : Function.Surjective π)
    (χ : Irr H) (n : ℤ) :
    inflate π hπ (Finsupp.single χ n) = Finsupp.single (inflateIrr π hπ χ) n := by
  simp [inflate]

@[simp] theorem inflate_add (π : G →* H) (hπ : Function.Surjective π)
    (β γ : VirtualCharacter H) :
    inflate π hπ (β + γ) = inflate π hπ β + inflate π hπ γ := Finsupp.mapDomain_add

theorem character_inflate (π : G →* H) (hπ : Function.Surjective π)
    (β : VirtualCharacter H) (g : G) :
    character (inflate π hπ β) g = character β (π g) := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ => simp [hβ, hγ]
  | single χ n => simp

/-- Every chosen irreducible realization of an inflated character is trivial
on the actual kernel; equivalence transports this from the literal pullback. -/
theorem inflateIrr_representation_eq_one [Finite G]
    (π : G →* H) (hπ : Function.Surjective π) (χ : Irr H) (g : G) (hg : π g = 1) :
    (inflateIrr π hπ χ).realization.representation g = 1 := by
  let e : Representation.Equiv (inflateIrr π hπ χ).realization.representation
      (χ.realization.pullback π hπ).representation :=
    OrdinaryIrreducibleCharacter.representationEquivOfCharacterEq
      (inflateIrr π hπ χ).realization_character
  have hs : (χ.realization.pullback π hπ).representation g = 1 := by
    change χ.realization.representation (π g) = 1
    rw [hg, map_one]
  apply LinearMap.ext
  intro v
  apply e.injective
  have he : e.toLinearEquiv ((inflateIrr π hπ χ).realization.representation g v) =
      (χ.realization.pullback π hπ).representation g (e.toLinearEquiv v) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  simpa only [hs, Module.End.one_apply] using he

end VirtualCharacter
end Feit

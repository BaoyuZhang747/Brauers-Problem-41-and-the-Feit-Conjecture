import Feit.TwiceOddOperatorCoverR2
import Feit.NormalSylowIntersectionR2

/-! The actual Sylow supplement in the full twice-odd operator cover.
The scalar quotient of odd order is retained throughout. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddSylowCoverR2
open TwiceOddOperatorCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

abbrev E := Ambient χ R hχ hfaithful B
abbrev N := normal χ R hχ hfaithful B
abbrev D := centralizer χ R hχ hfaithful B

def sylow : Sylow 2 (E χ R hχ hfaithful B) := Sylow.nonempty.some

abbrev normalSylow : Sylow 2 (N χ R hχ hfaithful B) :=
  NormalSylowIntersectionR2.sylow (N χ R hχ hfaithful B) (sylow χ R hχ hfaithful B)

def lower : Subgroup (E χ R hχ hfaithful B) :=
  D χ R hχ hfaithful B ⊔ (sylow χ R hχ hfaithful B : Subgroup _)

theorem centralizer_le_lower : D χ R hχ hfaithful B ≤ lower χ R hχ hfaithful B := le_sup_left

theorem center_normal_isTwoGroup (hZ : Nat.card (Subgroup.center T) = 2) :
    IsPGroup 2 (Subgroup.center (N χ R hχ hfaithful B)) := by
  have hz : IsPGroup 2 (Subgroup.center T) := IsPGroup.of_card (n := 1) (by simpa using hZ)
  exact hz.of_equiv (Subgroup.centerCongr (normalEquiv χ R hχ hfaithful B))

theorem normal_sup_lower
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) : N χ R hχ hfaithful B ⊔ lower χ R hχ hfaithful B = ⊤ :=
  TwiceOddCentralSylowGeometryR2.supplement _ _ _
    (outerQuotient_isTwoGroup χ R hχ hfaithful B hB hBtwo)

theorem normal_inf_lower (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B =
      N χ R hχ hfaithful B ⊓ (sylow χ R hχ hfaithful B : Subgroup _) :=
  TwiceOddCentralSylowGeometryR2.normal_intersection_central_sylow _ _ _
    (centralizer_le_center χ R hχ hfaithful B)
    (center_normal_isTwoGroup χ R hχ hfaithful B hZ)
    (scalar_quotient_odd χ R hχ hfaithful B hZ s hd hs)

theorem centralizer_inf_sylow (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    D χ R hχ hfaithful B ⊓ (sylow χ R hχ hfaithful B : Subgroup _) =
      N χ R hχ hfaithful B ⊓ D χ R hχ hfaithful B := by
  apply le_antisymm
  · exact le_inf (TwiceOddCentralSylowGeometryR2.central_sylow_inf_le _ _ _
      (scalar_quotient_odd χ R hχ hfaithful B hZ s hd hs)) inf_le_left
  · exact le_inf inf_le_right (TwiceOddCentralSylowGeometryR2.normal_central_inf_le_sylow _ _ _
      (centralizer_le_center χ R hχ hfaithful B)
      (center_normal_isTwoGroup χ R hχ hfaithful B hZ))

instance normal_isPerfect : Group.IsPerfect (N χ R hχ hfaithful B) :=
  Group.IsPerfect.ofSurjective (f := (normalEquiv χ R hχ hfaithful B).toMonoidHom)
    (normalEquiv χ R hχ hfaithful B).surjective

theorem intersection_proper (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B < N χ R hχ hfaithful B := by
  let : Nontrivial (Subgroup.center T) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial T := Function.Injective.nontrivial (Subgroup.center T).subtype_injective
  let : Nontrivial (N χ R hχ hfaithful B) := (normalEquiv χ R hχ hfaithful B).symm.toEquiv.nontrivial
  rw [normal_inf_lower χ R hχ hfaithful B hZ s hd hs]
  exact NormalSylowIntersectionR2.intersection_proper _ _

def intersectionEquiv (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    (normalSylow χ R hχ hfaithful B) ≃*
      (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B)) := by
  change ((sylow χ R hχ hfaithful B : Subgroup _).subgroupOf (N χ R hχ hfaithful B)) ≃* _
  rw [← Subgroup.inf_subgroupOf_left]
  exact (Subgroup.subgroupOfEquivOfLe (show N χ R hχ hfaithful B ⊓
      (sylow χ R hχ hfaithful B : Subgroup _) ≤ N χ R hχ hfaithful B from inf_le_left)).trans
    (MulEquiv.subgroupCongr (normal_inf_lower χ R hχ hfaithful B hZ s hd hs).symm)

end Feit.TwiceOddSylowCoverR2

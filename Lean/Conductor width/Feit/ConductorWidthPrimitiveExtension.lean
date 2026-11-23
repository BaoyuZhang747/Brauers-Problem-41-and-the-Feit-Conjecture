import Feit.ConductorWidthPrimitiveSupport
import Feit.ConductorWidthPrimitiveFaithful
import Feit.MultiplicityOneMackeyR6

/-! An ordinary irreducible extension of a primitive normal character is
primitive. The product cover is proved from irreducible restriction, and the
required Mackey equality and arbitrary-inducer convention are kernel theorems. -/

noncomputable section
namespace Feit.ConductorWidth

theorem primitive_extension
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) (χ : OrdinaryIrreducibleCharacter G)
    (hθ : θ.IsPrimitive)
    (hext : ∀ n : N, χ.character (n : G) = θ.character n) : χ.IsPrimitive := by
  classical
  rintro ⟨H, hH, ψ, hind⟩
  have hsup := sup_eq_top_of_induced_irreducible_restriction N H θ χ ψ hext hind
  have hcover : ∀ a : G, ∃ n : N, ∃ h : H, a = (n : G) * (h : G) := by
    intro a
    have ha : a ∈ N ⊔ H := by rw [hsup]; trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  let j : H.subgroupOf N →* H := {
    toFun := fun c => ⟨((c : N) : G), c.property⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  let R : Representation ℂ (H.subgroupOf N) (Fin ψ.dimension → ℂ) :=
    ψ.representation.comp j
  have hrestrict : θ.character = inducedCharacterFunction (H.subgroupOf N) R.character := by
    funext n
    calc
      θ.character n = χ.character (n : G) := (hext n).symm
      _ = inducedCharacterFunction H ψ.character (n : G) := congrFun hind (n : G)
      _ = inducedCharacterFunction (H.subgroupOf N) R.character n :=
        MultiplicityOneMackeyR6.restrict_induced H N hcover ψ n
  have hinter : H.subgroupOf N = ⊤ := by
    by_contra hproper
    exact hθ.not_induced_from_representation (H.subgroupOf N) hproper R hrestrict
  have hNH : N ≤ H := by
    intro n hn
    have hm : (⟨n, hn⟩ : N) ∈ H.subgroupOf N := by rw [hinter]; trivial
    exact hm
  exact hH ((sup_eq_right.mpr hNH).symm.trans hsup)

theorem faithful_primitive_extension
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) (χ : OrdinaryIrreducibleCharacter G)
    (hprim : θ.IsPrimitive) (hfaith : Function.Injective θ.representation)
    (hext : ∀ n : N, χ.character (n : G) = θ.character n)
    (hc : Subgroup.centralizer (N : Set G) = ⊥) :
    χ.IsPrimitive ∧ Function.Injective χ.representation :=
  ⟨primitive_extension N θ χ hprim hext,
    faithful_extension_of_trivial_centralizer N θ χ hfaith hext hc⟩

end Feit.ConductorWidth

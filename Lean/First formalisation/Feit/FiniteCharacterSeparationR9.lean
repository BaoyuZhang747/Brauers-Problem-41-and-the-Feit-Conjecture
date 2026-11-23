import Feit.CyclicCharacterRestriction

/-! A subgroup of the complex dual of a finite abelian group is the whole
dual when it separates points. This uses the actual finite annihilator
order anti-isomorphism; no cardinality or perfection premise is added. -/
noncomputable section
namespace Feit.FiniteCharacterSeparationR9
variable (G : Type*) [CommGroup G] [Finite G]

theorem subgroup_eq_top (H : Subgroup (G→*ℂˣ))
    (hsep : ∀g:G,(∀φ∈H,φ g=1)→g=1) : H=⊤ := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let E := CommGroup.subgroupOrderIsoSubgroupMonoidHom G ℂ
  have hb : E.symm (OrderDual.toDual H)=(⊥ : Subgroup G) := by
    ext g
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff]
    constructor
    · intro hg
      exact hsep g hg
    · intro hg φ hφ
      have hg1 : g=1 := hg
      rw [hg1,map_one]
  have ht : E.symm (OrderDual.toDual (⊤ : Subgroup (G→*ℂˣ)))=(⊥ : Subgroup G) :=
    E.symm.map_bot
  exact E.symm.injective (hb.trans ht.symm)

theorem surjective_of_separates (A : Type*) [Group A] (phi : A→*(G→*ℂˣ))
    (hsep : ∀g:G,(∀a:A,phi a g=1)→g=1) : Function.Surjective phi := by
  have hr : phi.range=⊤ := subgroup_eq_top G phi.range (fun g hg=>
    hsep g (fun a=>hg (phi a) ⟨a,rfl⟩))
  intro chi
  have hm : chi∈phi.range := by rw [hr]; trivial
  exact hm

end Feit.FiniteCharacterSeparationR9

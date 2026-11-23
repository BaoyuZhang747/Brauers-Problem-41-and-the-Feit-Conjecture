import Feit.ModularCyclicCoefficient
import Feit.CharacterTypes

/-!
# Multiplicity-free actual ordinary restriction for a cyclic quotient

The checked modular Clifford proof identifies each occurring isotypic component
with one copy of its constituent.  Factoring every actual intertwiner through
that component bounds the Hom dimension by Schur's lemma.  Thus the literal
ordinary character pairing is zero or one, without a multiplicity assumption.
-/

noncomputable section
namespace Feit.CyclicOrdinaryRestrictionR3

open Representation

section IsotypicHom

variable {K H V W : Type*} [Field K] [IsAlgClosed K] [Group H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (ρ : Representation K H V) [IsIrreducible ρ] (τ : Representation K H W)

omit [IsAlgClosed K] [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Every map from the simple source lands in its actual isotypic component. -/
theorem hom_mem_isotypic (f : ρ.asModule →ₗ[MonoidAlgebra K H] τ.asModule)
    (v : ρ.asModule) : f v ∈ isotypicComponent (MonoidAlgebra K H) τ.asModule ρ.asModule := by
  by_cases hf : f = 0
  · simp [hf]
  · have hi := f.injective_or_eq_zero.resolve_right hf
    have hr : f.range ≤ isotypicComponent (MonoidAlgebra K H) τ.asModule ρ.asModule :=
      le_sSup ⟨(LinearEquiv.ofInjective f hi).symm⟩
    exact hr ⟨v, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A single-copy isotypic component gives an injection of the actual Hom
space into the source endomorphisms. -/
def homIntoEnd
    (e : isotypicComponent (MonoidAlgebra K H) τ.asModule ρ.asModule
      ≃ₗ[MonoidAlgebra K H] ρ.asModule) :
    IntertwiningMap ρ τ →ₗ[K] IntertwiningMap ρ ρ where
  toFun f := (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm
    (e.toLinearMap.comp ((IntertwiningMap.equivLinearMapAsModule ρ τ f).codRestrict _
      (hom_mem_isotypic ρ τ _)))
  map_add' f g := by
    apply (IntertwiningMap.equivLinearMapAsModule ρ ρ).injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    ext v
    change e ⟨f v + g v, _⟩ = e ⟨f v, _⟩ + e ⟨g v, _⟩
    exact e.map_add
      ⟨f v, hom_mem_isotypic ρ τ (IntertwiningMap.equivLinearMapAsModule ρ τ f) v⟩
      ⟨g v, hom_mem_isotypic ρ τ (IntertwiningMap.equivLinearMapAsModule ρ τ g) v⟩
  map_smul' c f := by
    apply (IntertwiningMap.equivLinearMapAsModule ρ ρ).injective
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    ext v
    change e ⟨c • f v, _⟩ = c • e ⟨f v, _⟩
    exact e.map_smul_of_tower c
      ⟨f v, hom_mem_isotypic ρ τ (IntertwiningMap.equivLinearMapAsModule ρ τ f) v⟩

omit [IsAlgClosed K] [FiniteDimensional K V] [FiniteDimensional K W] in
theorem homIntoEnd_injective
    (e : isotypicComponent (MonoidAlgebra K H) τ.asModule ρ.asModule
      ≃ₗ[MonoidAlgebra K H] ρ.asModule) : Function.Injective (homIntoEnd ρ τ e) := by
  intro f g h
  ext v
  have he := congrArg (fun z : IntertwiningMap ρ ρ => z v) h
  change e _ = e _ at he
  exact congrArg Subtype.val (e.injective he)

omit [FiniteDimensional K W] in
theorem hom_finrank_le_one
    (e : isotypicComponent (MonoidAlgebra K H) τ.asModule ρ.asModule
      ≃ₗ[MonoidAlgebra K H] ρ.asModule) :
    Module.finrank K (IntertwiningMap ρ τ) ≤ 1 := by
  have h := LinearMap.finrank_le_finrank_of_injective (homIntoEnd_injective ρ τ e)
  simpa only [IsIrreducible.finrank_intertwiningMap_self] using h

end IsotypicHom

variable {G V W : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (σ : Representation ℂ G V) [IsIrreducible σ]
  (ρ : Representation ℂ N W) [IsIrreducible ρ]

/-- Every occurring actual normal irreducible has Hom multiplicity one. -/
theorem hom_finrank_eq_one
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Module.finrank ℂ (IntertwiningMap ρ (σ.comp N.subtype)) = 1 := by
  obtain ⟨f, hf⟩ := hAbove
  let S := ModularConstituentImage.image N σ ρ f
  let : IsSimpleModule (MonoidAlgebra ℂ N) S :=
    ModularConstituentImage.image_simple N σ ρ f hf
  let e := ModularConstituentImage.imageModuleEquiv N σ ρ f hf
  have hC : isotypicComponent (MonoidAlgebra ℂ N)
      (Representation.asModule (σ.comp N.subtype)) ρ.asModule = ModularInertiaComponent.component N σ S :=
    e.isotypicComponent_eq
  let E := (LinearEquiv.ofEq _ _ hC).trans
    ((ModularCyclicCoefficient.componentEquiv N σ S).trans e.symm)
  have hle := hom_finrank_le_one ρ (σ.comp N.subtype) E
  have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨f, hf⟩
  omega

/-- The ordinary restriction pairing is literally one on every actual constituent. -/
theorem pairing_eq_one (χ : Irr G) (θ : Irr N)
    (hAbove : Irr.LiesAbove N.subtype θ χ) :
    characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) = 1 := by
  let : IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : IsIrreducible θ.realization.representation := θ.realization.irreducible
  rw [Irr.pairing_eq_finrank, hom_finrank_eq_one N χ.realization.representation
    θ.realization.representation
      ((Irr.liesAbove_iff_nonzero_intertwiner N.subtype θ χ).mp hAbove)]
  simp

/-- Every literal ordinary restriction coefficient is zero or one. -/
theorem pairing_zero_or_one (χ : Irr G) (θ : Irr N) :
    characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) = 0 ∨
    characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) = 1 := by
  by_cases h : Irr.LiesAbove N.subtype θ χ
  · exact Or.inr (pairing_eq_one N χ θ h)
  · exact Or.inl (not_ne_iff.mp h)

end Feit.CyclicOrdinaryRestrictionR3

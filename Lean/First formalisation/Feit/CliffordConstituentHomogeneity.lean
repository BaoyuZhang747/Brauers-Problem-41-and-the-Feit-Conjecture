import Feit.PrimitiveHomogeneous

/-! Actual homogeneous restriction from identification of all ordinary constituents. -/

noncomputable section
namespace Feit.CliffordConstituentHomogeneity

variable {G W : Type*} [Group G] [Finite G]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (σ : Representation ℂ G W) (θ : OrdinaryIrreducibleCharacter G)

set_option backward.isDefEq.respectTransparency false in
/-- If all actual simple constituents have the prescribed trace, the actual
representation is isotypic of that type. -/
theorem isotypic_of_constituents
    (h : ∀ β : OrdinaryIrreducibleCharacter G,
      (∃ f : Representation.IntertwiningMap β.representation σ, f ≠ 0) →
        β.character = θ.character) :
    IsIsotypicOfType (MonoidAlgebra ℂ G) σ.asModule θ.representation.asModule := by
  intro m hm
  letI : Module ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    RestrictScalars.module ℂ (MonoidAlgebra ℂ G) m
  let τ := Representation.ofModule (k := ℂ) (G := G) m
  let f := submoduleIntertwiner σ m
  have hinj : Function.Injective f := submoduleIntertwiner_injective σ m
  letI : FiniteDimensional ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    Module.Finite.of_injective f.toLinearMap hinj
  letI : Representation.IsIrreducible τ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule m).mp hm
  let β := ordinaryRealization τ
  let E := (coordinateRepresentationEquiv τ).symm
  let F : Representation.IntertwiningMap β.representation σ := f.comp E.toIntertwiningMap
  have hF : F ≠ 0 := by
    have hFinj : Function.Injective F := hinj.comp E.injective
    let : Nonempty (Fin β.dimension) := ⟨⟨0, β.degree_pos⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin β.dimension → ℂ)
    intro hzero
    apply hv
    apply hFinj
    rw [hzero]
    rfl
  have hchar : τ.character = θ.representation.character :=
    (ordinaryRealization_character τ).symm.trans (h β ⟨F, hF⟩)
  obtain ⟨A⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    τ θ.representation hchar
  exact ⟨(ofModuleAsModuleEquiv (G := G) (M := m)).symm.trans
    (LinearEquiv.ofBijective
      (Representation.IntertwiningMap.equivLinearMapAsModule τ θ.representation A.toIntertwiningMap)
      A.bijective)⟩

/-- The homogeneous multiplicity is constructed from the actual semisimple
module, not supplied as a restriction conclusion. -/
theorem exists_multiple_of_constituents
    (h : ∀ β : OrdinaryIrreducibleCharacter G,
      (∃ f : Representation.IntertwiningMap β.representation σ, f ≠ 0) →
        β.character = θ.character) :
    ∃ m : ℕ, σ.character = fun g => (m : ℂ) * θ.character g :=
  exists_character_multiple_of_isIsotypicOfType θ.representation σ
    (isotypic_of_constituents σ θ h)

end Feit.CliffordConstituentHomogeneity

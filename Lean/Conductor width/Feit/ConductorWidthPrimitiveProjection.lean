import Feit.ConductorWidthInductionStages
import Feit.ConductorWidthTensorFactors
import Feit.ConductorWidthProductInduction

/-! A proper projection of an inducing subgroup contradicts primitivity
of that external tensor factor. The intermediate irreducible and its tensor
factors are constructed from the actual induction presentation. -/

noncomputable section
namespace Feit.ConductorWidth

theorem not_induced_of_first_projection_proper
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (π : OrdinaryIrreducibleCharacter (G × H))
    (hπ : ∀ g h, π.character (g, h) = χ.character g * ψ.character h)
    (hprim : χ.IsPrimitive) (J : Subgroup (G × H))
    (hproper : J.map (MonoidHom.fst G H) ≠ ⊤)
    (ξ : OrdinaryIrreducibleCharacter J) :
    π.character ≠ inducedCharacterFunction J ξ.character := by
  intro hind
  let P := J.map (MonoidHom.fst G H)
  have hJL : J ≤ P.prod (⊤ : Subgroup H) := by
    intro x hx
    exact ⟨⟨x, hx, rfl⟩, Subgroup.mem_top _⟩
  obtain ⟨η, hη⟩ := exists_irreducible_intermediate J (P.prod (⊤ : Subgroup H)) hJL π ξ hind
  let η' := η.pullbackOfEquiv (productInducingEquiv (H := H) P).symm
  letI := η'.irreducible
  obtain ⟨β, γ, hfactor⟩ := exists_external_character_product η'.representation
  have hηfactor : ∀ x : P.prod (⊤ : Subgroup H),
      η.character x = β.character ⟨x.val.1, x.property.1⟩ * γ.character x.val.2 := by
    intro x
    have hh := congrFun hfactor (productInducingEquiv P x)
    change η.character ((productInducingEquiv P).symm (productInducingEquiv P x)) = _ at hh
    rw [(productInducingEquiv P).symm_apply_apply] at hh
    exact hh
  have hprod : ∀ g h, χ.character g * ψ.character h =
      inducedCharacterFunction P β.character g * γ.character h := by
    intro g h
    exact (hπ g h).symm.trans ((congrFun hη (g, h)).trans
      (induced_product_of_character_eq P β γ η hηfactor g h))
  have hχ := (left_factor_eq_of_product_eq χ ψ γ
    (inducedCharacterFunction P β.character) hprod).1
  exact hprim ⟨P, hproper, β, hχ⟩

end Feit.ConductorWidth

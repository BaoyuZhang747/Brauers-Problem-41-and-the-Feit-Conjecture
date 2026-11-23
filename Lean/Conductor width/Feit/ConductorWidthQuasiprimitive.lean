import Feit.ModularCliffordInduction
import Feit.ModularConstituentImage
import Feit.HomogeneousQuotient

/-! Primitive ordinary characters restrict homogeneously to every normal
subgroup. This discharges the old explicit Clifford input by reusing the
actual retained inertia-component coinduction equivalence. No correspondence
or homogeneity statement is supplied as a reference assumption. -/

noncomputable section
namespace Feit.ConductorWidth
open Representation NormalSubmoduleConjugation

variable {G : Type*} [Group G] [Finite G]

theorem primitive_representation_inertia_eq_top
    (N : Subgroup G) [N.Normal]
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive)
    (θ : OrdinaryIrreducibleCharacter N)
    (hocc : ∃ f : IntertwiningMap θ.representation (χ.representation.comp N.subtype), f ≠ 0) :
    NormalRepresentationInertia.inertia N θ.representation = ⊤ := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI := χ.irreducible
  letI := θ.irreducible
  obtain ⟨f, hf⟩ := hocc
  let S := ModularConstituentImage.image N χ.representation θ.representation f
  letI : IsSimpleModule (MonoidAlgebra ℂ N) S :=
    ModularConstituentImage.image_simple N χ.representation θ.representation f hf
  have hI : ModularInertiaComponent.inertia N χ.representation S = ⊤ := by
    by_contra hproper
    let R := ModularInertiaComponent.representation N χ.representation S
    have he := ModularCliffordInduction.coinductionEquiv N χ.representation S
    have hc : χ.character = inducedCharacterFunction
        (ModularInertiaComponent.inertia N χ.representation S) R.character :=
      (Representation.char_iso he).trans (coind_character_eq_inducedCharacterFunction _ _)
    exact hp.not_induced_from_representation _ hproper R hc
  rw [ModularConstituentImage.image_inertia_eq N χ.representation θ.representation f hf] at hI
  exact hI

theorem primitive_constituent_invariant
    (N : Subgroup G) [N.Normal]
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive)
    (θ : OrdinaryIrreducibleCharacter N)
    (hocc : ∃ f : IntertwiningMap θ.representation (χ.representation.comp N.subtype), f ≠ 0) :
    ∀ g : G, ∀ n : N,
      θ.character (NormalInductionCriterion.normalConjugation N g n) = θ.character n := by
  have ht := primitive_representation_inertia_eq_top N χ hp θ hocc
  intro g n
  have hm : g⁻¹ ∈ NormalRepresentationInertia.inertia N θ.representation := by
    rw [ht]
    exact Subgroup.mem_top _
  obtain ⟨e⟩ := hm
  have hc := congrFun (Representation.char_iso e) n
  change θ.character n = θ.character (MulAut.conjNormal g⁻¹ n) at hc
  have hn : MulAut.conjNormal g⁻¹ n = NormalInductionCriterion.normalConjugation N g n := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply, NormalInductionCriterion.normalConjugation_coe, inv_inv]
  rw [hn] at hc
  exact hc.symm

theorem primitive_restriction_homogeneous
    (N : Subgroup G) [N.Normal]
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) :
    ∃ θ : OrdinaryIrreducibleCharacter N, ∃ m : ℕ, 0 < m ∧
      ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n := by
  letI : Nonempty (Fin χ.dimension) := ⟨⟨0, χ.degree_pos⟩⟩
  obtain ⟨θ, f, hf⟩ := exists_ordinary_irreducible_intertwiner (χ.representation.comp N.subtype)
  obtain ⟨m, hm, hc⟩ := PrimitiveHomogeneous.homogeneous_of_invariant_constituent N χ θ
    ⟨f, hf⟩ (primitive_constituent_invariant N χ hp θ ⟨f, hf⟩)
  exact ⟨θ, m, hm, hc⟩

theorem primitive_quasiprimitive (χ : OrdinaryIrreducibleCharacter G)
    (hp : χ.IsPrimitive) : χ.HasHomogeneousNormalRestrictions :=
  fun N _ => primitive_restriction_homogeneous N χ hp

end Feit.ConductorWidth

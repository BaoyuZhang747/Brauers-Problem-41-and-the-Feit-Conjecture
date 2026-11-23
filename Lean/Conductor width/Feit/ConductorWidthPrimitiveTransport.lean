import Feit.InductionTransport
import Feit.CharacterTransport

/-! # Primitivity is invariant under an actual group isomorphism

An inducing subgroup is pulled back as a literal subgroup, its inducing
ordinary irreducible is transported by the restricted isomorphism, and
the retained finite-sum induction transport theorem identifies the trace.
-/

noncomputable section
namespace Feit.OrdinaryIrreducibleCharacter

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

theorem isPrimitive_iff_of_character_eq {χ ψ : OrdinaryIrreducibleCharacter G}
    (h : χ.character = ψ.character) : χ.IsPrimitive ↔ ψ.IsPrimitive := by
  simp only [IsPrimitive, h]

theorem not_isPrimitive_pullbackOfEquiv (χ : OrdinaryIrreducibleCharacter G)
    (e : H ≃* G) (hn : ¬ χ.IsPrimitive) : ¬ (χ.pullbackOfEquiv e).IsPrimitive := by
  classical
  obtain ⟨P, hP, β, hβ⟩ := χ.not_isPrimitive_iff.mp hn
  let Q : Subgroup H := P.comap e.toMonoidHom
  have hmem : ∀ x : H, e x ∈ P ↔ x ∈ Q := fun _ => Iff.rfl
  let E : Q ≃* P := InductionTransport.subgroupEquiv e Q P hmem
  have hQ : Q ≠ ⊤ := by
    intro heq
    apply hP
    apply top_unique
    intro g _
    have hg : e.symm g ∈ Q := by rw [heq]; trivial
    change e (e.symm g) ∈ P at hg
    simpa only [e.apply_symm_apply] using hg
  intro hp
  apply hp
  refine ⟨Q, hQ, β.pullbackOfEquiv E, ?_⟩
  funext h
  change χ.character (e h) =
    inducedCharacterFunction Q (fun q => β.character (E q)) h
  rw [hβ]
  exact (InductionTransport.induced e Q P hmem β.character h).symm

/-- The primitive predicate is unchanged by an actual change of group coordinates. -/
theorem isPrimitive_pullbackOfEquiv_iff (χ : OrdinaryIrreducibleCharacter G)
    (e : H ≃* G) : (χ.pullbackOfEquiv e).IsPrimitive ↔ χ.IsPrimitive := by
  classical
  constructor
  · intro hp
    by_contra hn
    exact not_isPrimitive_pullbackOfEquiv χ e hn hp
  · intro hp
    by_contra hn
    have hn' := not_isPrimitive_pullbackOfEquiv (χ.pullbackOfEquiv e) e.symm hn
    have hchar : ((χ.pullbackOfEquiv e).pullbackOfEquiv e.symm).character = χ.character := by
      funext g
      change χ.character (e (e.symm g)) = χ.character g
      rw [e.apply_symm_apply]
    exact hn' ((isPrimitive_iff_of_character_eq hchar).mpr hp)

end Feit.OrdinaryIrreducibleCharacter

import Feit.ConductorWidthPrimitiveProjection
import Feit.ConductorWidthInductionImage
import Feit.ConductorWidthSubdirectSplit

/-! Primitivity of actual external tensor products. A proper inducing
subgroup has a proper projection whenever the product has no proper
subdirect subgroup. Induction in stages and character factor recovery
then contradict primitivity of the corresponding factor. -/

noncomputable section
namespace Feit.ConductorWidth

theorem projection_surjective_of_map_eq_top
    {G H : Type*} [Group G] [Group H] (J : Subgroup G) (f : G →* H)
    (hf : J.map f = ⊤) : Function.Surjective (f ∘ J.subtype) := by
  intro h
  have hh : h ∈ J.map f := hf ▸ Subgroup.mem_top h
  obtain ⟨g, hg, hgh⟩ := hh
  exact ⟨⟨g, hg⟩, hgh⟩

theorem primitive_externalTensor_of_subdirect
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hsub : ∀ J : Subgroup (G × H),
      Function.Surjective (Prod.fst ∘ J.subtype) →
      Function.Surjective (Prod.snd ∘ J.subtype) → J = ⊤) :
    (χ.externalTensor ψ).IsPrimitive := by
  classical
  rintro ⟨J, hJ, ξ, hind⟩
  by_cases hf : J.map (MonoidHom.fst G H) = ⊤
  · have hs : J.map (MonoidHom.snd G H) ≠ ⊤ := by
      intro hs
      exact hJ (hsub J (projection_surjective_of_map_eq_top J _ hf)
        (projection_surjective_of_map_eq_top J _ hs))
    let e : (G × H) ≃* (H × G) := MulEquiv.prodComm
    let L : Subgroup (H × G) := J.map e.toMonoidHom
    have hL : L.map (MonoidHom.fst H G) ≠ ⊤ := by
      intro htop
      apply hs
      apply top_unique
      intro h _
      have hh : h ∈ L.map (MonoidHom.fst H G) := htop ▸ Subgroup.mem_top h
      obtain ⟨x, hx, hxh⟩ := hh
      obtain ⟨y, hy, hyx⟩ := hx
      exact ⟨y, hy, by rw [← hyx] at hxh; exact hxh⟩
    obtain ⟨η, hη⟩ := transport_induced_presentation e J ξ (χ.externalTensor ψ) hind
    have hswap : ∀ h g,
        ((χ.externalTensor ψ).pullbackOfEquiv e.symm).character (h, g) =
          ψ.character h * χ.character g := by
      intro h g
      change (χ.externalTensor ψ).character (g, h) = _
      rw [OrdinaryIrreducibleCharacter.externalTensor_character, mul_comm]
    exact not_induced_of_first_projection_proper ψ χ _ hswap hψ L hL η hη
  · exact not_induced_of_first_projection_proper χ ψ _
      (OrdinaryIrreducibleCharacter.externalTensor_character χ ψ) hχ J hf ξ hind

universe u

/-- Lemma 3.2: the actual external tensor product of primitive characters
of pairwise nonisomorphic finite simple factors is primitive. -/
theorem finExternalTensor_isPrimitive :
    ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
      [∀ i, IsSimpleGroup (A i)]
      (χ : ∀ i, OrdinaryIrreducibleCharacter (A i)),
      Pairwise (fun i j => ¬ Nonempty (A i ≃* A j)) →
      (∀ i, (χ i).IsPrimitive) → (finExternalTensor n A χ).IsPrimitive := by
  intro n
  induction n with
  | zero =>
      intro A _ _ _ χ _ _
      rintro ⟨J, hJ, ξ, hind⟩
      apply hJ
      apply top_unique
      intro g _
      have hg : g = 1 := Subsingleton.elim _ _
      rw [hg]
      exact J.one_mem
  | succ n ih =>
      intro A _ _ _ χ hne hprim
      have ht := ih (fun i : Fin n => A i.succ) (fun i => χ i.succ)
        (fun i j hij => hne (fun heq => hij (Fin.succ_injective n heq)))
        (fun i => hprim i.succ)
      have hp := primitive_externalTensor_of_subdirect (χ 0)
        (finExternalTensor n (fun i => A i.succ) (fun i => χ i.succ))
        (hprim 0) ht (subdirect_first_tail_eq_top A hne)
      exact (OrdinaryIrreducibleCharacter.isPrimitive_pullbackOfEquiv_iff _
        (finProductSplit A)).mpr hp

end Feit.ConductorWidth

import Feit.ConductorWidthCode

/-! # Repeated columns preserve the binary covering invariant -/
noncomputable section
namespace Feit.ConductorWidth.Code

variable {I J : Type*} [Fintype I] [Fintype J]

def repeatMap (σ : J → I) : (I → F₂) →ₗ[F₂] (J → F₂) where
  toFun b := b ∘ σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem repeatMap_injective {σ : J → I} (hσ : Function.Surjective σ) :
    Function.Injective (repeatMap σ) := by
  intro b b' h
  funext i
  obtain ⟨j, rfl⟩ := hσ i
  exact congrFun h j

def repeated (B : Submodule F₂ (I → F₂)) (σ : J → I) : Submodule F₂ (J → F₂) :=
  B.map (repeatMap σ)

theorem repeated_fullSupport {B : Submodule F₂ (I → F₂)} (hB : FullSupport B) (σ : J → I) :
    FullSupport (repeated B σ) := by
  intro j
  obtain ⟨b, hb⟩ := hB (σ j)
  exact ⟨⟨repeatMap σ b, b, b.property, rfl⟩, hb⟩

theorem wordsCover_repeated_iff (B : Submodule F₂ (I → F₂)) {σ : J → I}
    (hσ : Function.Surjective σ) (n : ℕ) : WordsCover (repeated B σ) n ↔ WordsCover B n := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    have lift (j : Fin n) : ∃ b : B, repeatMap σ b = (w j : J → F₂) := by
      obtain ⟨b, hb, heq⟩ := (w j).property
      exact ⟨⟨b, hb⟩, heq⟩
    choose v hv using lift
    refine ⟨v, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := hσ i
    obtain ⟨a, ha⟩ := hw j
    have heq := congrFun (hv a) j
    exact ⟨a, fun hz => ha (heq.symm.trans hz)⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun a => ⟨repeatMap σ (w a), w a, (w a).property, rfl⟩, fun j => ?_⟩
    exact hw (σ j)

theorem repeated_wordWidth (B : Submodule F₂ (I → F₂)) {σ : J → I}
    (hσ : Function.Surjective σ) : wordWidth (repeated B σ) = wordWidth B := by
  unfold wordWidth
  congr 1
  exact Set.ext fun n => wordsCover_repeated_iff B hσ n

theorem repeated_coveringDimension {B : Submodule F₂ (I → F₂)} (hB : FullSupport B)
    {σ : J → I} (hσ : Function.Surjective σ) :
    coveringDimension (repeated B σ) = coveringDimension B := by
  rw [coveringDimension_eq_wordWidth (repeated_fullSupport hB σ),
    repeated_wordWidth B hσ, coveringDimension_eq_wordWidth hB]

theorem repeated_finrank (B : Submodule F₂ (I → F₂)) {σ : J → I}
    (hσ : Function.Surjective σ) :
    Module.finrank F₂ (repeated B σ) = Module.finrank F₂ B :=
  (Submodule.equivMapOfInjective (repeatMap σ) (repeatMap_injective hσ) B).finrank_eq.symm

end Feit.ConductorWidth.Code

import Feit.ConductorWidthCodeRepeat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! # The binary simplex code attains its full dimension as covering dimension -/
noncomputable section
namespace Feit.ConductorWidth.Code

variable (V : Type*) [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V]

abbrev NonzeroDual := {f : Module.Dual F₂ V // f ≠ 0}

noncomputable instance nonzeroDualFintype : Fintype (NonzeroDual V) := by
  letI : Finite (Module.Dual F₂ V) := Module.finite_of_finite F₂
  exact Fintype.ofFinite _

def simplexMap : V →ₗ[F₂] (NonzeroDual V → F₂) where
  toFun x f := f.val x
  map_add' x y := by ext f; exact (f : Module.Dual F₂ V).map_add x y
  map_smul' a x := by ext f; exact (f : Module.Dual F₂ V).map_smul a x

def simplex : Submodule F₂ (NonzeroDual V → F₂) := LinearMap.range (simplexMap V)

theorem simplexMap_injective : Function.Injective (simplexMap V) := by
  intro x y h
  have hf : ∀ f : Module.Dual F₂ V, f (x - y) = 0 := by
    intro f
    by_cases hz : f = 0
    · simp [hz]
    · simpa [simplexMap, map_sub, sub_eq_zero] using congrFun h ⟨f, hz⟩
  exact sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff F₂ (x - y)).mp hf)

theorem simplex_fullSupport : FullSupport (simplex V) := by
  intro f
  have h : ∃ x : V, f.val x ≠ 0 := by
    by_contra h
    push_neg at h
    exact f.property (LinearMap.ext h)
  obtain ⟨x, hx⟩ := h
  exact ⟨⟨simplexMap V x, x, rfl⟩, hx⟩

theorem simplexMap_fullSupport_iff (D : Submodule F₂ V) :
    FullSupport (D.map (simplexMap V)) ↔ D = ⊤ := by
  constructor
  · intro h
    have hz (f : Module.Dual F₂ V) (hf : f ∈ D.dualAnnihilator) : f = 0 := by
      by_contra hn
      obtain ⟨w, hw⟩ := h ⟨f, hn⟩
      obtain ⟨x, hx, he⟩ := w.property
      apply hw
      exact (congrFun he ⟨f, hn⟩).symm.trans (((Submodule.mem_dualAnnihilator f).mp hf) x hx)
    apply top_unique
    intro x _
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff D x).mp
    intro f hf
    simp [hz f hf]
  · rintro rfl
    simpa [Submodule.map_top, simplex] using simplex_fullSupport V

theorem simplex_fullSubcode_eq (D : Submodule F₂ (NonzeroDual V → F₂))
    (hD : D ≤ simplex V) (hfull : FullSupport D) : D = simplex V := by
  have hm : (D.comap (simplexMap V)).map (simplexMap V) = D :=
    Submodule.map_comap_eq_self hD
  have ht : D.comap (simplexMap V) = ⊤ :=
    (simplexMap_fullSupport_iff V _).mp (hm.symm ▸ hfull)
  rw [← hm, ht, Submodule.map_top]
  rfl

theorem simplex_finrank : Module.finrank F₂ (simplex V) = Module.finrank F₂ V :=
  LinearMap.finrank_range_of_inj (simplexMap_injective V)

theorem simplex_coveringDimension :
    coveringDimension (simplex V) = Module.finrank F₂ V := by
  obtain ⟨D, hD, hfull, hdim⟩ := (simplex_fullSupport V).coveringDimension_spec
  have he := simplex_fullSubcode_eq V D hD hfull
  rw [← hdim, he, simplex_finrank]

theorem simplex_wordWidth : wordWidth (simplex V) = Module.finrank F₂ V := by
  rw [← coveringDimension_eq_wordWidth (simplex_fullSupport V), simplex_coveringDimension]

theorem simplex_length : Fintype.card (NonzeroDual V) = 2 ^ Module.finrank F₂ V - 1 := by
  classical
  letI : Finite (Module.Dual F₂ V) := Module.finite_of_finite F₂
  letI : Fintype (Module.Dual F₂ V) := Fintype.ofFinite _
  rw [Fintype.card_subtype_compl (fun f : Module.Dual F₂ V => f = 0)]
  rw [Module.card_eq_pow_finrank (K := F₂) (V := Module.Dual F₂ V),
    Subspace.dual_finrank_eq, Fintype.card_subtype_eq]
  simp only [F₂, ZMod.card]

theorem repeated_simplex_properties {J : Type*} [Fintype J]
    (σ : J → NonzeroDual V) (hσ : Function.Surjective σ) :
    FullSupport (repeated (simplex V) σ) ∧
      coveringDimension (repeated (simplex V) σ) = Module.finrank F₂ V ∧
      Module.finrank F₂ (repeated (simplex V) σ) = Module.finrank F₂ V :=
  ⟨repeated_fullSupport (simplex_fullSupport V) σ,
    (repeated_coveringDimension (simplex_fullSupport V) hσ).trans (simplex_coveringDimension V),
    (repeated_finrank (simplex V) hσ).trans (simplex_finrank V)⟩

end Feit.ConductorWidth.Code

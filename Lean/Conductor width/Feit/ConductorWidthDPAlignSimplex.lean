import Feit.ConductorWidthCodeSimplex

/-! The intermediate support-cardinality formula in the final conductor-width
manuscript, lines 309--312.  This supplements, without changing, the accepted
annihilator proof of the sharpness endpoint. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Code

variable (V : Type*) [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V]

/-- Coordinates in the support of the image of the actual subspace under the
simplex evaluation map. -/
def simplexSupport (D : Submodule F₂ V) : Set (NonzeroDual V) :=
  {f | ∃ x : V, x ∈ D ∧ f.val x ≠ 0}

theorem mem_simplexSupport_iff (D : Submodule F₂ V) (f : NonzeroDual V) :
    f ∈ simplexSupport V D ↔
      ∃ w : D.map (simplexMap V), (w : NonzeroDual V → F₂) f ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hn⟩
    exact ⟨⟨simplexMap V x, x, hx, rfl⟩, hn⟩
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx, he⟩ := w.property
    refine ⟨x, hx, ?_⟩
    change (simplexMap V x) f ≠ 0
    rw [he]
    exact hw

/-- A dimension-j subspace in a dimension-k binary simplex code has
`2^k - 2^(k-j)` support coordinates.  The count is on the actual nonzero
dual-coordinate set, not a separately supplied numeric surrogate. -/
theorem simplex_support_card (D : Submodule F₂ V) :
    Nat.card (simplexSupport V D) =
      2 ^ Module.finrank F₂ V -
        2 ^ (Module.finrank F₂ V - Module.finrank F₂ D) := by
  classical
  letI : Finite (Module.Dual F₂ V) := Module.finite_of_finite F₂
  letI : Fintype (Module.Dual F₂ V) := Fintype.ofFinite _
  let e : simplexSupport V D ≃
      {f : Module.Dual F₂ V // f ∉ D.dualAnnihilator} :=
    { toFun := fun f => ⟨f.val.val, by
        intro hf
        obtain ⟨x, hx, hn⟩ := f.property
        exact hn ((Submodule.mem_dualAnnihilator _).mp hf x hx)⟩
      invFun := fun f => ⟨⟨f.val, by
        intro hz
        exact f.property (hz ▸ D.dualAnnihilator.zero_mem)⟩, by
        by_contra hn
        apply f.property
        apply (Submodule.mem_dualAnnihilator _).mpr
        intro x hx
        by_contra hfx
        exact hn ⟨x, hx, hfx⟩⟩
      left_inv := fun f => by rfl
      right_inv := fun f => by rfl }
  have hann : Module.finrank F₂ D.dualAnnihilator =
      Module.finrank F₂ V - Module.finrank F₂ D := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    omega
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  change Fintype.card (Module.Dual F₂ V) - Fintype.card D.dualAnnihilator = _
  rw [Module.card_eq_pow_finrank (K := F₂) (V := Module.Dual F₂ V),
    Module.card_eq_pow_finrank (K := F₂) (V := D.dualAnnihilator),
    Subspace.dual_finrank_eq, hann]
  simp only [F₂, ZMod.card]

/-- Literal support count in the image code, using only original coordinates
and actual members of the mapped subspace. -/
theorem simplex_image_support_card (D : Submodule F₂ V) :
    Nat.card {f : NonzeroDual V |
      ∃ w : D.map (simplexMap V), (w : NonzeroDual V → F₂) f ≠ 0} =
      2 ^ Module.finrank F₂ V -
        2 ^ (Module.finrank F₂ V - Module.finrank F₂ D) := by
  have he : {f : NonzeroDual V |
      ∃ w : D.map (simplexMap V), (w : NonzeroDual V → F₂) f ≠ 0} =
      simplexSupport V D := by
    ext f
    exact (mem_simplexSupport_iff V D f).symm
  rw [he]
  exact simplex_support_card V D

theorem simplex_image_finrank (D : Submodule F₂ V) :
    Module.finrank F₂ (D.map (simplexMap V)) = Module.finrank F₂ D :=
  (Submodule.equivMapOfInjective (simplexMap V) (simplexMap_injective V) D).finrank_eq.symm

end Feit.ConductorWidth.Code

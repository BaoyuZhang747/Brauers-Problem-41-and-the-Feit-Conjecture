import Feit.B3LinearOriginalRationalMatchedR48
import Feit.TensorCentralInvariance

/-! Original fixed-faithful D4(2) upper and lower characters on the same
semidirect product. The literal quotient square to the printed W(E8)
constructs the surjective map and inflates its precise rational extension.
That extension derives invariance of the actual central character, so the
lower line is constructed on Z(U) semidirect Q without a direct-product
assumption. Full actor identification and final matching are separate joins.
The actual W(E8)/cover/table identification remains internal raw data. -/
noncomputable section
set_option Elab.async false
namespace Feit.D4TwoFixedCentralCharactersR54
open E6OriginalBorelAmbientR44

variable {U K W Q : Type} [Group U] [Group K] [Group W] [Group Q]
  (a : Q →* MulAut U) (pi : U →* K) (j : K →* W) (r : Q →* W)
  (hcov : ∀ q u, j (pi (a q u)) = r q * j (pi u) * (r q)⁻¹)

def quotientMap : (U ⋊[a] Q) →* W :=
  SemidirectProduct.lift (j.comp pi) r (by
    intro q
    ext u
    exact hcov q u)

@[simp] theorem quotientMap_inl (u : U) :
    quotientMap a pi j r hcov (SemidirectProduct.inl u) = j (pi u) := by
  simp only [quotientMap, SemidirectProduct.lift_inl, MonoidHom.comp_apply]

@[simp] theorem quotientMap_inr (q : Q) :
    quotientMap a pi j r hcov (SemidirectProduct.inr q) = r q := by
  simp only [quotientMap, SemidirectProduct.lift_inr]

include hcov in
theorem quotientMap_surjective (hpi : Function.Surjective pi)
    (hcover : ∀ w : W, ∃ k q, j k * r q = w) :
    Function.Surjective (quotientMap a pi j r hcov) := by
  intro w
  obtain ⟨k, q, h⟩ := hcover w
  obtain ⟨u, hu⟩ := hpi k
  refine ⟨⟨u, q⟩, ?_⟩
  change j (pi u) * r q = w
  rw [hu]
  exact h

def centerStable (q : Q) (u : U) (hu : u ∈ Subgroup.center U) :
    a q u ∈ Subgroup.center U :=
  (centerMapOfSurjective (a q).toMonoidHom (a q).surjective ⟨u, hu⟩).property

include hcov in
/-- The published input is only the rational extension on the literal W
quotient. Both ambient characters, their rationality, and central invariance
are derived on the same original U semidirect Q. -/
theorem exists_original_characters
    (hpi : Function.Surjective pi)
    (hcover : ∀ w : W, ∃ k q, j k * r q = w)
    (rho : OrdinaryIrreducibleCharacter K) (chi : OrdinaryIrreducibleCharacter U)
    (hchi : ∀ u, chi.character u = rho.character (pi u))
    (hpublished : ∃ XW : OrdinaryIrreducibleCharacter W,
      XW.field = ⊥ ∧ ∀ k, XW.character (j k) = rho.character k) :
    ∃ (X : OrdinaryIrreducibleCharacter (U ⋊[a] Q))
      (Y : lower a (Subgroup.center U) (centerStable a) →* ℂˣ),
      (∀ u, X.character (SemidirectProduct.inl u) = chi.character u) ∧
      X.field = ⊥ ∧
      (∀ z : Subgroup.center U,
        Y ⟨SemidirectProduct.inl z.val, z.property⟩ = chi.centralCharacter z) ∧
      (∀ q, Y ⟨SemidirectProduct.inr q, (Subgroup.center U).one_mem⟩ = 1) ∧
      characterField (fun y => (Y y : ℂ)) = ⊥ ∧ chi.field = ⊥ ∧
      (∀ q u, chi.character (a q u) = chi.character u) := by
  obtain ⟨XW, hWrational, hWrestrict⟩ := hpublished
  let p := quotientMap a pi j r hcov
  let hp := quotientMap_surjective a pi j r hcov hpi hcover
  let X := XW.pullback p hp
  have hX (u : U) : X.character (SemidirectProduct.inl u) = chi.character u := by
    change XW.character (p (SemidirectProduct.inl u)) = chi.character u
    rw [quotientMap_inl, hWrestrict, hchi]
  have hXfield : X.field = ⊥ := (XW.pullback_field p hp).trans hWrational
  have hchifield : chi.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro u
    rw [← hX u]
    exact hXfield ▸ mem_characterField X.character (SemidirectProduct.inl u)
  have hinv (q : Q) (u : U) : chi.character (a q u) = chi.character u := by
    rw [← hX (a q u), SemidirectProduct.inl_aut, map_inv, X.character_conj, hX]
  have hnu (q : Q) (z : Subgroup.center U) :
      chi.centralCharacter ⟨a q z, centerStable a q z z.property⟩ =
        chi.centralCharacter z :=
    chi.centralCharacter_invariant_of_character_invariant (a q) (hinv q) z
  let Y := B3LinearOriginalRationalMatchedR48.lowerLine a (Subgroup.center U)
    (centerStable a) chi.centralCharacter hnu
  have hrat (z : Subgroup.center U) : ∃ q : ℚ, (chi.centralCharacter z : ℂ) = q := by
    have hz : (chi.centralCharacter z : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
      hchifield ▸ chi.centralCharacter_mem_field z
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hz
    exact ⟨q, hq.symm⟩
  have hYfield : characterField (fun y => (Y y : ℂ)) = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    exact B3LinearOriginalRationalMatchedR48.lowerLine_rational a (Subgroup.center U)
      (centerStable a) chi.centralCharacter hnu hrat
  exact ⟨X, Y, hX, hXfield,
    B3LinearOriginalRationalMatchedR48.lowerLine_base a (Subgroup.center U)
      (centerStable a) chi.centralCharacter hnu,
    B3LinearOriginalRationalMatchedR48.lowerLine_actor a (Subgroup.center U)
      (centerStable a) chi.centralCharacter hnu,
    hYfield, hchifield, hinv⟩

end Feit.D4TwoFixedCentralCharactersR54

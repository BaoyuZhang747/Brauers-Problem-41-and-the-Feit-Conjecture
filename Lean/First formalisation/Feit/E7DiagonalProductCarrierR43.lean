import Feit.FixedCoverCarrierLineR36
import Feit.E7DiagonalSamePairR43

/-! Original diagonal-field product step: construct beta on L*Tdelta from
the same kappa and actual field action on Tdelta. The corrected generator
fixes L but need not centralize Tdelta. Product equivalence is reused. -/

noncomputable section
namespace Feit.E7DiagonalProductCarrierR43

variable {A : Type} [Group A] [Finite A]

theorem exists_product_line (L T : Subgroup A)
    (hc : ∀ l : L, ∀ t : T, Commute (l : A) (t : A)) (hd : Disjoint L T)
    (kappa : L →* ℂˣ) (h : A)
    (hfix : ∀ l : L, h * (l : A) * h⁻¹ = l)
    (field : MulAut T) (hfield : ∀ t : T, (field t : A) = h * (t : A) * h⁻¹) :
    ∃ beta : (L ⊔ T : Subgroup A) →* ℂˣ,
      characterField (fun b => (beta b : ℂ)) = characterField (fun l => (kappa l : ℂ)) ∧
      (∀ l : L, beta ⟨l.val, (show L ≤ L ⊔ T from le_sup_left) l.property⟩ = kappa l) ∧
      (∀ t : T, beta ⟨t.val, (show T ≤ L ⊔ T from le_sup_right) t.property⟩ = 1) ∧
      h ∈ Subgroup.normalizer ((L ⊔ T : Subgroup A) : Set A) ∧
      ∀ b : (L ⊔ T : Subgroup A), ∀ hb : h * (b : A) * h⁻¹ ∈ (L ⊔ T : Subgroup A),
        beta ⟨h * (b : A) * h⁻¹, hb⟩ = beta b := by
  let e := FixedCoverCarrierLineR36.productEquiv L T hc hd
  let beta : (L ⊔ T : Subgroup A) →* ℂˣ :=
    (kappa.comp (MonoidHom.fst L T)).comp e.symm.toMonoidHom
  have hb (v : L × T) : beta (e v) = kappa v.1 := by
    simp only [beta, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rfl
  have he (v : L × T) : (e (v.1, field v.2) : A) = h * (e v : A) * h⁻¹ := by
    change (v.1 : A) * (field v.2 : A) = h * ((v.1 : A) * (v.2 : A)) * h⁻¹
    calc
      (v.1 : A) * (field v.2 : A) =
          (h * (v.1 : A) * h⁻¹) * (h * (v.2 : A) * h⁻¹) := by rw [hfix, hfield]
      _ = h * ((v.1 : A) * (v.2 : A)) * h⁻¹ := by group
  have hn : h ∈ Subgroup.normalizer ((L ⊔ T : Subgroup A) : Set A) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    apply le_antisymm
    · rintro _ ⟨b, hbmem, rfl⟩
      obtain ⟨v, hv⟩ := e.surjective ⟨b, hbmem⟩
      have hv' : (e v : A) = b := congrArg Subtype.val hv
      change h * b * h⁻¹ ∈ (L ⊔ T : Subgroup A)
      rw [← hv', ← he]
      exact (e (v.1, field v.2)).property
    · intro b hbmem
      let v := e.symm ⟨b, hbmem⟩
      let w : L × T := (v.1, field.symm v.2)
      refine ⟨(e w : A), (e w).property, ?_⟩
      change h * (e w : A) * h⁻¹ = b
      rw [← he]
      have hw : (w.1, field w.2) = v := Prod.ext rfl (field.apply_symm_apply v.2)
      rw [hw]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hbmem⟩)
  refine ⟨beta, ?_, ?_, ?_, hn, ?_⟩
  · have h1 := characterField_comp_eq_of_surjective
      (fun v : L × T => (kappa v.1 : ℂ)) e.symm e.symm.surjective
    have h2 := characterField_comp_eq_of_surjective (fun l : L => (kappa l : ℂ))
      (Prod.fst : L × T → L) (fun l => ⟨(l, 1), rfl⟩)
    exact h1.trans h2
  · intro l
    have hl : (⟨l.val, (show L ≤ L ⊔ T from le_sup_left) l.property⟩ : (L ⊔ T : Subgroup A)) =
        e (l, 1) := by
      apply Subtype.ext
      change (l : A) = (l : A) * 1
      exact (mul_one _).symm
    rw [hl, hb]
  · intro t
    have ht : (⟨t.val, (show T ≤ L ⊔ T from le_sup_right) t.property⟩ : (L ⊔ T : Subgroup A)) =
        e (1, t) := by
      apply Subtype.ext
      change (t : A) = 1 * (t : A)
      exact (one_mul _).symm
    rw [ht, hb, map_one]
  · intro b hmem
    obtain ⟨v, rfl⟩ := e.surjective b
    have hh : (⟨h * (e v : A) * h⁻¹, hmem⟩ : (L ⊔ T : Subgroup A)) =
        e (v.1, field v.2) := Subtype.ext (he v).symm
    rw [hh, hb, hb]

end Feit.E7DiagonalProductCarrierR43

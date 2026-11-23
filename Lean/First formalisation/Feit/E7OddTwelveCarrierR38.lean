import Feit.E7DiagonalNormalizedCarrierLineR38
import Feit.E6OriginalLowerConclusionR38
import Feit.E6OriginalCarrierFieldsR38

/-! The same normalized diagonal carrier for lit:e7-odd-subgroup.
The Lang-derived geometry is joined to its same lower line. The return
on every field coset element is deduced from the actual intersection. -/

noncomputable section
namespace Feit.E7OddTwelveCarrierR38
open CyclicNormCarrier

variable {G : Type*} [Group G] [Finite G]

/-- The same coefficient ratio is constant on the entire original S-fiber. -/
theorem ratio_fiber (D S B : Subgroup G) [S.Normal] (h : G)
    (hSD : S ≤ D) (hinter : carrier B h ⊓ D = B)
    (Y : carrier B h →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hB : ∀ b : B, (Y (Subgroup.inclusion (le_carrier B h) b) : ℂ) ∈ K)
    (alpha : cyclotomicClosureˣ)
    (hh : Y (generator B h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, (z : ℂ) ∈ K → sigma z = z) :
    (∀ x : carrier B h, (x : G) ∈ D →
      (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x = 1) ∧
    ∀ x : carrier B h, QuotientGroup.mk' S (x : G) = QuotientGroup.mk' S h →
      (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x =
        CyclotomicKummerCocycle.complexRatio alpha sigma := by
  let R := LinearCharacterGalois.coefficient sigma Y * Y⁻¹
  have hD (x : carrier B h) (hx : (x : G) ∈ D) : R x = 1 := by
    let b : B := ⟨(x : G), hinter.le ⟨x.property, hx⟩⟩
    have he : Subgroup.inclusion (le_carrier B h) b = x := Subtype.ext rfl
    exact E6OriginalCarrierFieldsR38.ratio_fixed Y K sigma hfix x (by
      rw [← he]
      exact hB b)
  refine ⟨hD, ?_⟩
  intro x hx
  have hxS : (x : G) / h ∈ S := QuotientGroup.eq_iff_div_mem.mp hx
  have hz : R x / R (generator B h) = 1 := by
    rw [← map_div]
    exact hD (x / generator B h) (hSD hxS)
  exact (eq_of_div_eq_one hz).trans
    (E6OriginalCarrierFieldsR38.ratio_generator Y (generator B h) alpha hh sigma)

/-- Join the literal Lang-derived geometry to the same lower line and all fibers.
The power, normalization and quotient data are internal native/original-model
obligations, not additional cited carrier or return premises. -/
theorem exists_carrier (D S L Delta : Subgroup G) [D.Normal] [S.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ S) (hSD : S ≤ D) (hDeltaD : Delta ≤ D)
    (hSDelta : S ⊔ Delta = D) (hnoncomm : ¬ IsMulCommutative S)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (hdisjoint : L ⊓ Delta = ⊥) (h : G)
    (hhL : h ∈ Subgroup.centralizer (L : Set G))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set G))
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D h) = ⊤)
    (n : L) (hpower : h ^ period D h = (n : G))
    (lambda : L →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hlambda : characterField (fun l => (lambda l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ period D h =
      lambda n) :
    let H := carrier (L ⊔ Delta) h
    H < ⊤ ∧ S ⊔ H = ⊤ ∧ H ⊓ D = L ⊔ Delta ∧
      H ⊓ S = L ⊔ (Delta ⊓ S) ∧
    ∃ Y : H →* ℂˣ,
      (∀ l : L, Y (Subgroup.inclusion (le_sup_left.trans (le_carrier _ h)) l) = lambda l) ∧
      (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (le_carrier _ h)) d) = 1) ∧
      Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
      characterField (fun x : (H ⊓ S : Subgroup G) =>
        (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = K ∧
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        (∀ z : cyclotomicClosure, (z : ℂ) ∈ K → sigma z = z) →
        (∀ x : H, (x : G) ∈ D → (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x = 1) ∧
        ∀ x : H, QuotientGroup.mk' S (x : G) = QuotientGroup.mk' S h →
          (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x =
            CyclotomicKummerCocycle.complexRatio alpha sigma := by
  let B : Subgroup G := L ⊔ Delta
  let H := carrier B h
  obtain ⟨beta, hbetaL, hbetaDelta, hbetaField⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hc hdisjoint lambda
  obtain ⟨hn, hinv⟩ := E6OriginalBaseLineR38.invariant L Delta hc h hhL hhDelta
    lambda beta hbetaL hbetaDelta
  have hBD : B ≤ D := sup_le (hLS.trans hSD) hDeltaD
  have hp : h ^ period D h ∈ B := by
    rw [hpower]
    exact (show L ≤ B from le_sup_left) n.property
  have hcompat : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ period D h =
      beta ⟨h ^ period D h, hp⟩ := by
    have he : (⟨h ^ period D h, hp⟩ : B) = Subgroup.inclusion le_sup_left n :=
      Subtype.ext hpower
    rw [he, hbetaL]
    exact halpha
  obtain ⟨hHD, Y, hYB, hYh⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line D B h
    hBD hn hp beta _ hinv hcompat
  have hMC : H ⊓ S ≤ B := (inf_le_inf_left H hSD).trans hHD.le
  have hproperS : H ⊓ S < S :=
    E6OriginalLowerConclusionR38.lower_proper H S L Delta hc hMC hnoncomm
  have hproper : H < ⊤ := lt_top_iff_ne_top.mpr (by
    intro he
    exact (ne_of_lt hproperS) (by rw [he, top_inf_eq]))
  have hcover : S ⊔ H = ⊤ := E6OriginalLowerConclusionR38.original_cover S Delta D H
    hSDelta (le_sup_right.trans (le_carrier B h))
    (CyclicNormCarrier.ambient_cover D B h hgen)
  have hinter : H ⊓ S = L ⊔ (Delta ⊓ S) := by
    calc
      H ⊓ S = (H ⊓ D) ⊓ S := by rw [inf_assoc, inf_eq_right.mpr hSD]
      _ = B ⊓ S := by rw [hHD]
      _ = L ⊔ (Delta ⊓ S) := E6OriginalLowerConclusionR38.lower_intersection L Delta S hLS hc
  have hfield : characterField (fun x : (H ⊓ S : Subgroup G) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = K := by
    rw [E6OriginalLowerConclusionR38.lower_field H S B L (le_carrier B h)
      le_sup_left hLS hMC lambda beta Y hYB hbetaL hbetaField, hlambda]
  refine ⟨hproper, hcover, hHD, hinter, Y, ?_, ?_, hYh, hfield, ?_⟩
  · intro l
    change Y (Subgroup.inclusion (le_carrier B h) (Subgroup.inclusion le_sup_left l)) = _
    rw [hYB, hbetaL]
  · intro d
    change Y (Subgroup.inclusion (le_carrier B h) (Subgroup.inclusion le_sup_right d)) = _
    rw [hYB, hbetaDelta]
  · intro sigma hfix
    apply ratio_fiber D S B h hSD hHD Y K _ alpha hYh sigma hfix
    intro b
    rw [hYB, ← hlambda, ← hbetaField]
    exact mem_characterField (fun b => (beta b : ℂ)) b

end Feit.E7OddTwelveCarrierR38

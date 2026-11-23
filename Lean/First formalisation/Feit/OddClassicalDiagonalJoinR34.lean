import Feit.TorusGeneratedLineExtensionR19
import Feit.FiniteTorusCyclotomicOrbitsR6

/-! The diagonal-torus step in the odd classical unipotent construction.
The norm carrier W centralizes only its C4 subgroup C. The extra torus T
is normalized by W and is killed by the extended line; it is not assumed
centralized by the Frobenius word. All subgroup intersections, the full
lower value field, and the return of that same extension are deduced here.
The intermediate equality W ∩ D = C is supplied by the native norm proof,
not by a published-input predicate. -/
noncomputable section
set_option Elab.async false
open scoped Pointwise
namespace Feit.OddClassicalDiagonalJoinR34

variable {A : Type*} [Group A]

theorem factors (W T : Subgroup A)
    (hn : W ≤ Subgroup.normalizer (T : Set A)) (x : ↥(W ⊔ T)) :
    ∃ w : W, ∃ t : T, (w : A) * (t : A) = x := by
  have hx : (x : A) ∈ (W : Set A) * (T : Set A) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right W T hn]
    exact x.property
  obtain ⟨w, hw, t, ht, he⟩ := hx
  exact ⟨⟨w, hw⟩, ⟨t, ht⟩, he⟩

/-- The full lower subgroup includes the square torus, not just C4. -/
theorem intersection (D N C W T : Subgroup A)
    (hND : N ≤ D) (hTD : T ≤ D) (hWD : W ⊓ D = C) (hCN : C ≤ N)
    (hn : W ≤ Subgroup.normalizer (T : Set A)) :
    (W ⊔ T) ⊓ N = C ⊔ (T ⊓ N) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, t, he⟩ := factors W T hn ⟨x, hx.1⟩
    change (w : A) * (t : A) = x at he
    have hwD : (w : A) ∈ D := by
      have hm := D.mul_mem (hND hx.2) (D.inv_mem (hTD t.property))
      rw [← he, mul_inv_cancel_right] at hm
      exact hm
    have hwC : (w : A) ∈ C := hWD.le ⟨w.property, hwD⟩
    have htN : (t : A) ∈ N := by
      have hm := N.mul_mem (N.inv_mem (hCN hwC)) hx.2
      rw [← he, inv_mul_cancel_left] at hm
      exact hm
    rw [← he]
    exact Subgroup.mul_mem_sup hwC ⟨t.property, htN⟩
  · apply sup_le
    · exact le_inf ((hWD.ge.trans inf_le_left).trans le_sup_left) hCN
    · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right

theorem supplement (D N W T : Subgroup A)
    (hNT : N ⊔ T = D) (hDW : D ⊔ W = ⊤) : N ⊔ (W ⊔ T) = ⊤ := by
  calc
    N ⊔ (W ⊔ T) = (N ⊔ T) ⊔ W := by ac_rfl
    _ = ⊤ := by rw [hNT, hDW]

theorem disjoint (D C W T : Subgroup A)
    (hTD : T ≤ D) (hWD : W ⊓ D = C) (hCT : C ⊓ T = ⊥) : W ⊓ T = ⊥ := by
  apply bot_unique
  intro x hx
  exact hCT.le ⟨hWD.le ⟨hx.1, hTD hx.2⟩, hx.2⟩

theorem hom_ext (W T : Subgroup A)
    (hn : W ≤ Subgroup.normalizer (T : Set A)) {B : Type*} [Monoid B]
    (f g : ↥(W ⊔ T) →* B)
    (hW : ∀ w : W, f ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ = g ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩)
    (hT : ∀ t : T, f ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ = g ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩) :
    f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨w, t, he⟩ := factors W T hn x
  have hx : x = (⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ : ↥(W ⊔ T)) *
      ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ := Subtype.ext he.symm
  rw [hx, map_mul, map_mul, hW, hT]

variable [Finite A]

/-- Extend the already chosen norm line once, before any coefficient action. -/
theorem exists_extension (D C W T : Subgroup A)
    (hTD : T ≤ D) (hWD : W ⊓ D = C) (hCT : C ⊓ T = ⊥)
    (hn : W ≤ Subgroup.normalizer (T : Set A))
    (hcomm : ∀ w v : W, w * v = v * w) (Y0 : W →* ℂˣ) :
    ∃ Y : ↥(W ⊔ T) →* ℂˣ,
      (∀ x : ↥(W ⊔ T), (x : A) ∈ T → Y x = 1) ∧
      Y.comp (Subgroup.inclusion (show W ≤ W ⊔ T from le_sup_left)) = Y0 := by
  obtain ⟨Y, hYT, hYW⟩ := TorusGeneratedLineExtensionR19.exists_line W T hn hcomm Y0 (by
    intro w hw
    have hw1 : (w : A) = 1 := Subgroup.mem_bot.mp
      ((disjoint D C W T hTD hWD hCT).le ⟨w.property, hw⟩)
    have hw1' : w = 1 := Subtype.ext hw1
    rw [hw1', map_one])
  exact ⟨Y, hYT, MonoidHom.ext hYW⟩

/-- Killing T preserves exactly the original C4 field on the full lower group. -/
theorem lower_field (D N C W T : Subgroup A)
    (hND : N ≤ D) (hTD : T ≤ D) (hWD : W ⊓ D = C) (hCN : C ≤ N)
    (hn : W ≤ Subgroup.normalizer (T : Set A))
    (Y0 : W →* ℂˣ) (Y : ↥(W ⊔ T) →* ℂˣ)
    (hYT : ∀ x : ↥(W ⊔ T), (x : A) ∈ T → Y x = 1)
    (hYW : Y.comp (Subgroup.inclusion (show W ≤ W ⊔ T from le_sup_left)) = Y0) :
    characterField (fun x : ↥((W ⊔ T) ⊓ N) =>
      (Y ⟨x, x.property.1⟩ : ℂ)) =
    characterField (fun c : C => (Y0 ⟨c, (hWD.ge c.property).1⟩ : ℂ)) := by
  apply le_antisymm
  · apply characterField_mono_range
    rintro z ⟨x, rfl⟩
    obtain ⟨w, t, he⟩ := factors W T hn ⟨x, x.property.1⟩
    change (w : A) * (t : A) = (x : A) at he
    have hwD : (w : A) ∈ D := by
      have hm := D.mul_mem (hND x.property.2) (D.inv_mem (hTD t.property))
      rw [← he, mul_inv_cancel_right] at hm
      exact hm
    have hwC : (w : A) ∈ C := hWD.le ⟨w.property, hwD⟩
    refine ⟨⟨w, hwC⟩, ?_⟩
    have hx : (⟨x, x.property.1⟩ : ↥(W ⊔ T)) =
        (⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ : ↥(W ⊔ T)) * ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ :=
      Subtype.ext he.symm
    have hw := DFunLike.congr_fun hYW w
    change Y ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ = Y0 w at hw
    change (Y0 w : ℂ) = (Y ⟨x, x.property.1⟩ : ℂ)
    rw [hx, map_mul, hYT ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ t.property, mul_one, hw]
  · apply characterField_mono_range
    rintro z ⟨c, rfl⟩
    have hcW := (hWD.ge c.property).1
    refine ⟨⟨c, (show W ≤ W ⊔ T from le_sup_left) hcW, hCN c.property⟩, ?_⟩
    exact congrArg (fun v : ℂˣ => (v : ℂ)) (DFunLike.congr_fun hYW ⟨c, hcW⟩)

/-- The return on W extends across T with the SAME ambient quotient line. -/
theorem coefficient_return (W T : Subgroup A)
    (hn : W ≤ Subgroup.normalizer (T : Set A))
    (Y0 : W →* ℂˣ) (Y : ↥(W ⊔ T) →* ℂˣ)
    (hYT : ∀ x : ↥(W ⊔ T), (x : A) ∈ T → Y x = 1)
    (hYW : Y.comp (Subgroup.inclusion (show W ≤ W ⊔ T from le_sup_left)) = Y0)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ell : A →* ℂˣ)
    (hell : ∀ t : T, ell t = 1)
    (hreturn : LinearCharacterGalois.coefficient sigma Y0 = (ell.comp W.subtype) * Y0) :
    LinearCharacterGalois.coefficient sigma Y = (ell.comp (W ⊔ T).subtype) * Y := by
  apply hom_ext W T hn
  · intro w
    have hc := FiniteTorusCyclotomicOrbitsR6.coefficient_comp sigma Y
      (Subgroup.inclusion (show W ≤ W ⊔ T from le_sup_left))
    rw [hYW, hreturn] at hc
    have hw := DFunLike.congr_fun hc w
    have hv := DFunLike.congr_fun hYW w
    change Y ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ = Y0 w at hv
    change ell w * Y0 w = LinearCharacterGalois.coefficient sigma Y
      ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ at hw
    change LinearCharacterGalois.coefficient sigma Y ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩ =
      ell w * Y ⟨w, (show W ≤ W ⊔ T from le_sup_left) w.property⟩
    rw [hv]
    exact hw.symm
  · intro t
    have hy := hYT ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ t.property
    have hc : (LinearCharacterGalois.closure Y
        ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ : cyclotomicClosure) = 1 := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe, hy, Units.val_one,
        IntermediateField.coe_one]
    apply Units.ext
    change (LinearCharacterGalois.coefficient sigma Y ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ : ℂ) =
      ((ell t * Y ⟨t, (show T ≤ W ⊔ T from le_sup_right) t.property⟩ : ℂˣ) : ℂ)
    rw [LinearCharacterGalois.coefficient_coe, hc, map_one, hell t, hy, one_mul]
    rfl

end Feit.OddClassicalDiagonalJoinR34

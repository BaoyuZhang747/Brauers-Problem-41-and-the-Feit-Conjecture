import Feit.E7DiagonalCarrierReturnsR38

/-! Exact fields and coefficient ratios of the same E6 carrier line.
The only value inputs are the native construction's base and generator values. -/

noncomputable section
namespace Feit.E6OriginalCarrierFieldsR38
open CyclicNormCarrier

variable {G : Type*} [Group G] [Finite G]

/-- The prescribed generator adjoins exactly its value to the base field. -/
theorem carrier_field (B : Subgroup G) (h : G) (beta : B →* ℂˣ)
    (Y : carrier B h →* ℂˣ) (alpha : ℂˣ)
    (hB : ∀ b : B, Y (Subgroup.inclusion (le_carrier B h) b) = beta b)
    (hh : Y (generator B h) = alpha) :
    characterField (fun x => (Y x : ℂ)) =
      characterField (fun b => (beta b : ℂ)) ⊔ IntermediateField.adjoin ℚ {(alpha : ℂ)} := by
  let E := characterField (fun b => (beta b : ℂ)) ⊔
    IntermediateField.adjoin ℚ {(alpha : ℂ)}
  let U : Subgroup ℂˣ := {
    carrier := {z | (z : ℂ) ∈ E}
    one_mem' := E.one_mem
    mul_mem' := fun ha hb => E.mul_mem ha hb
    inv_mem' := by
      intro z hz
      change ((z⁻¹ : ℂˣ) : ℂ) ∈ E
      simpa only [Units.val_inv_eq_inv_val] using E.inv_mem hz }
  have hr : Y.range ≤ U := E7DiagonalCarrierReturnsR38.range_le B h Y U
    (fun b => by
      change (Y (Subgroup.inclusion (le_carrier B h) b) : ℂ) ∈ E
      rw [hB]
      exact (show characterField (fun b => (beta b : ℂ)) ≤ E from le_sup_left)
        (mem_characterField (fun b => (beta b : ℂ)) b))
    (by
      change (Y (generator B h) : ℂ) ∈ E
      rw [hh]
      exact (show IntermediateField.adjoin ℚ {(alpha : ℂ)} ≤ E from le_sup_right)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro x
    exact hr ⟨x, rfl⟩
  · apply sup_le
    · apply characterField_le_iff.mpr
      intro b
      rw [← hB b]
      exact mem_characterField (fun x => (Y x : ℂ)) _
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      rw [← hh]
      exact mem_characterField (fun x => (Y x : ℂ)) _

/-- On a value in the fixed field, the same line has trivial coefficient ratio. -/
theorem ratio_fixed (Y : G →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, (z : ℂ) ∈ K → sigma z = z)
    (x : G) (hx : (Y x : ℂ) ∈ K) :
    (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x = 1 := by
  have he : LinearCharacterGalois.coefficient sigma Y x = Y x := by
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe,
      hfix _ (by simpa only [LinearCharacterGalois.closure_coe] using hx),
      LinearCharacterGalois.closure_coe]
  change LinearCharacterGalois.coefficient sigma Y x * (Y x)⁻¹ = 1
  rw [he, mul_inv_cancel]

/-- The prescribed alpha gives the literal sigma(alpha)/alpha on h. -/
theorem ratio_generator (Y : G →* ℂˣ) (h : G) (alpha : cyclotomicClosureˣ)
    (hh : Y h = Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) h =
      CyclotomicKummerCocycle.complexRatio alpha sigma := by
  have hcl : (LinearCharacterGalois.closure Y h : cyclotomicClosure) = alpha := by
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hh
  apply Units.ext
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
    Units.val_inv_eq_inv_val, CyclotomicKummerCocycle.complexRatio, Units.coe_map]
  change (LinearCharacterGalois.coefficient sigma Y h : ℂ) * (Y h : ℂ)⁻¹ =
    ((CyclotomicKummerCocycle.ratio alpha sigma : cyclotomicClosure) : ℂ)
  rw [LinearCharacterGalois.coefficient_coe, hcl, hh,
    CyclotomicKummerCocycle.ratio_val, IntermediateField.coe_div]
  exact (div_eq_mul_inv _ _).symm

end Feit.E6OriginalCarrierFieldsR38

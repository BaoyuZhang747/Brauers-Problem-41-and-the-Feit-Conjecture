import Feit.CyclicNormCarrierGalois

/-! Returns of the actual diagonal carrier line.  The proof uses its
prescribed values on B and h, and does not require h to centralize B. -/

noncomputable section
namespace Feit.E7DiagonalCarrierReturnsR38
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

private theorem carrier_le_map_subgroup (B : Subgroup A) (h : A)
    (K : Subgroup (carrier B h))
    (hB : ∀ b : B, Subgroup.inclusion (le_carrier B h) b ∈ K)
    (hh : generator B h ∈ K) : K.map (carrier B h).subtype = carrier B h := by
  apply le_antisymm
  · rintro x ⟨y, _, rfl⟩
    exact y.property
  · change B ⊔ Subgroup.zpowers h ≤ K.map (carrier B h).subtype
    apply sup_le
    · intro b hb
      exact ⟨Subgroup.inclusion (le_carrier B h) ⟨b, hb⟩, hB ⟨b, hb⟩, rfl⟩
    · apply Subgroup.zpowers_le.mpr
      exact ⟨generator B h, hh, rfl⟩

private theorem carrier_hom_ext (B : Subgroup A) (h : A)
    (Y T : carrier B h →* ℂˣ)
    (hB : ∀ b : B, Y (Subgroup.inclusion (le_carrier B h) b) =
      T (Subgroup.inclusion (le_carrier B h) b))
    (hh : Y (generator B h) = T (generator B h)) : Y = T := by
  have he := carrier_le_map_subgroup B h (Y.eqLocus T) hB hh
  apply MonoidHom.ext
  intro x
  have hx : (x : A) ∈ (Y.eqLocus T).map (carrier B h).subtype := by
    rw [he]
    exact x.property
  obtain ⟨y, hy, hyx⟩ := hx
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

/-- The same line has the prescribed coefficient return on the whole carrier.
The character on A/D and its generator value are internal upper/lower
compatibility obligations; no return of Y is assumed. -/
theorem coefficient_return (D B : Subgroup A) [D.Normal] (h : A)
    (hBD : B ≤ D) (beta : B →* ℂˣ) (t : cyclotomicClosureˣ)
    (Y : carrier B h →* ℂˣ)
    (hYB : ∀ b : B, Y (Subgroup.inclusion (le_carrier B h) b) = beta b)
    (hYh : Y (generator B h) = Units.map cyclotomicClosure.subtype.toMonoidHom t)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ell : A ⧸ D →* ℂˣ)
    (hfix : LinearCharacterGalois.coefficient sigma beta = beta)
    (hgen : ell (QuotientGroup.mk' D h) = CyclotomicKummerCocycle.complexRatio t sigma) :
    LinearCharacterGalois.coefficient sigma Y =
      (ell.comp ((QuotientGroup.mk' D).comp (carrier B h).subtype)) * Y := by
  apply carrier_hom_ext B h
  · intro b
    have hcl : (LinearCharacterGalois.closure Y
        (Subgroup.inclusion (le_carrier B h) b) : cyclotomicClosure) =
        (LinearCharacterGalois.closure beta b : cyclotomicClosure) := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (hYB b)
    have hd : QuotientGroup.mk' D (b : A) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hBD b.property)
    apply Units.ext
    change (LinearCharacterGalois.coefficient sigma Y
      (Subgroup.inclusion (le_carrier B h) b) : ℂ) = _
    rw [LinearCharacterGalois.coefficient_coe, hcl]
    change (LinearCharacterGalois.coefficient sigma beta b : ℂ) =
      ((ell (QuotientGroup.mk' D (b : A)) : ℂ) *
        (Y (Subgroup.inclusion (le_carrier B h) b) : ℂ))
    rw [hfix, hd, map_one, Units.val_one, one_mul]
    exact (congrArg (fun z : ℂˣ => (z : ℂ)) (hYB b)).symm
  · have hcl : (LinearCharacterGalois.closure Y (generator B h) : cyclotomicClosure) = t := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) hYh
    apply Units.ext
    change (LinearCharacterGalois.coefficient sigma Y (generator B h) : ℂ) = _
    rw [LinearCharacterGalois.coefficient_coe, hcl]
    change (sigma (t : cyclotomicClosure) : ℂ) =
      (ell (QuotientGroup.mk' D h) : ℂ) * (Y (generator B h) : ℂ)
    rw [hgen, hYh]
    change (sigma (t : cyclotomicClosure) : ℂ) =
      ((CyclotomicKummerCocycle.ratio t sigma : cyclotomicClosure) : ℂ) * (t : ℂ)
    rw [CyclotomicKummerCocycle.ratio_val, IntermediateField.coe_div]
    have ht : (t : ℂ) ≠ 0 := by
      intro hz
      apply t.ne_zero
      apply Subtype.ext
      exact hz
    exact (div_mul_cancel₀ _ ht).symm

/-- A value bound follows from the two prescribed parts of this same line. -/
theorem range_le (B : Subgroup A) (h : A) (Y : carrier B h →* ℂˣ)
    (K : Subgroup ℂˣ)
    (hB : ∀ b : B, Y (Subgroup.inclusion (le_carrier B h) b) ∈ K)
    (hh : Y (generator B h) ∈ K) : Y.range ≤ K := by
  have he := carrier_le_map_subgroup B h (K.comap Y) hB hh
  rintro z ⟨x, rfl⟩
  have hx : (x : A) ∈ (K.comap Y).map (carrier B h).subtype := by
    rw [he]
    exact x.property
  obtain ⟨y, hy, hyx⟩ := hx
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

end Feit.E7DiagonalCarrierReturnsR38

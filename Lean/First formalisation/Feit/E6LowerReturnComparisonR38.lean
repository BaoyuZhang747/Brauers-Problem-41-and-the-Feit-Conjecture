import Feit.E6OriginalCarrierFieldsR38
import Mathlib.Algebra.Group.Prod

/-! The same E6 lower line returns with the quotient character selected for
the upper extension.  In split type the larger normal subgroup is derived
from the actual field coordinate; no lower return or extra normality is input. -/

noncomputable section
namespace Feit.E6LowerReturnComparisonR38
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

/-- The field-coordinate kernel is exactly the original D with gamma adjoined. -/
theorem split_field_kernel (D : Subgroup A) [D.Normal]
    {F Gamma : Type*} [Group F] [Group Gamma]
    (e : A ⧸ D ≃* F × Gamma) (gamma : A) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' D gamma) = (1, g))
    (hg : Subgroup.zpowers g = ⊤) :
    ((MonoidHom.fst F Gamma).comp
      (e.toMonoidHom.comp (QuotientGroup.mk' D))).ker =
        D ⊔ Subgroup.zpowers gamma := by
  apply le_antisymm
  · intro x hx
    have hx1 : (e (QuotientGroup.mk' D x)).1 = 1 := hx
    have hx2 : (e (QuotientGroup.mk' D x)).2 ∈ Subgroup.zpowers g := by
      rw [hg]
      exact Subgroup.mem_top _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx2
    have heq : QuotientGroup.mk' D x = QuotientGroup.mk' D (gamma ^ n) := by
      apply e.injective
      rw [map_zpow, map_zpow, hgamma]
      apply Prod.ext
      · change (e (QuotientGroup.mk' D x)).1 = (1 : F) ^ n
        simpa only [one_zpow] using hx1
      · exact hn.symm
    have hd : x / gamma ^ n ∈ D := QuotientGroup.eq_iff_div_mem.mp heq
    have hd' : x / gamma ^ n ∈ D ⊔ Subgroup.zpowers gamma :=
      (show D ≤ D ⊔ Subgroup.zpowers gamma from le_sup_left) hd
    have hn' : gamma ^ n ∈ D ⊔ Subgroup.zpowers gamma :=
      (show Subgroup.zpowers gamma ≤ D ⊔ Subgroup.zpowers gamma from le_sup_right)
        (Subgroup.zpow_mem_zpowers gamma n)
    simpa only [div_mul_cancel] using (D ⊔ Subgroup.zpowers gamma).mul_mem hd' hn'
  · apply sup_le
    · intro d hd
      change (e (QuotientGroup.mk' D d)).1 = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff d).mpr hd, map_one]
      rfl
    · apply Subgroup.zpowers_le.mpr
      change (e (QuotientGroup.mk' D gamma)).1 = 1
      rw [hgamma]

/-- The split construction's SAME Y returns with the SAME upper quotient line. -/
theorem split_lower_return (D C : Subgroup A) [D.Normal] (hCD : C ≤ D)
    {F Gamma : Type*} [Group F] [Group Gamma]
    (e : A ⧸ D ≃* F × Gamma) (gamma phi h : A) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' D gamma) = (1, g))
    (hg : Subgroup.zpowers g = ⊤)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (beta0 : carrier C gamma →* ℂˣ)
    (hbeta0 : ∀ c : C, beta0 (Subgroup.inclusion (le_carrier C gamma) c) = beta c)
    (hbetaGamma : beta0 (generator C gamma) = 1)
    (alpha : cyclotomicClosureˣ) (Y : carrier (carrier C gamma) h →* ℂˣ)
    (hYB : ∀ c : carrier C gamma,
      Y (Subgroup.inclusion (le_carrier (carrier C gamma) h) c) = beta0 c)
    (hYh : Y (generator (carrier C gamma) h) =
      Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (K : IntermediateField ℚ ℂ)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, (z : ℂ) ∈ K → sigma z = z)
    (ellD : A ⧸ D →* ℂˣ)
    (hellPhi : ellD (QuotientGroup.mk' D phi) =
      CyclotomicKummerCocycle.complexRatio alpha sigma)
    (hellGamma : ellD (QuotientGroup.mk' D gamma) = 1) :
    LinearCharacterGalois.coefficient sigma Y =
      (ellD.comp ((QuotientGroup.mk' D).comp (carrier (carrier C gamma) h).subtype)) * Y := by
  let fieldCoordinate : A →* F := (MonoidHom.fst F Gamma).comp
    (e.toMonoidHom.comp (QuotientGroup.mk' D))
  let D0 : Subgroup A := fieldCoordinate.ker
  letI : D0.Normal := MonoidHom.normal_ker fieldCoordinate
  have hD0 : D0 = D ⊔ Subgroup.zpowers gamma :=
    split_field_kernel D e gamma g hgamma hg
  have hC0 : carrier C gamma ≤ D0 := by
    rw [hD0]
    exact sup_le_sup hCD le_rfl
  let aD : A →* ℂˣ := ellD.comp (QuotientGroup.mk' D)
  have hkill : D0 ≤ aD.ker := by
    rw [hD0]
    apply sup_le
    · intro d hd
      change ellD (QuotientGroup.mk' D d) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff d).mpr hd, map_one]
    · apply Subgroup.zpowers_le.mpr
      exact hellGamma
  let ell0 : A ⧸ D0 →* ℂˣ := QuotientGroup.lift D0 aD hkill
  have hgen : ell0 (QuotientGroup.mk' D0 h) =
      CyclotomicKummerCocycle.complexRatio alpha sigma := by
    change ellD (QuotientGroup.mk' D h) = _
    rw [hh]
    exact hellPhi
  have hbeta0K : characterField (fun c => (beta0 c : ℂ)) ≤ K := by
    rw [E6OriginalCarrierFieldsR38.carrier_field C gamma beta beta0 1 hbeta0 hbetaGamma]
    apply sup_le hbetaK
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact K.one_mem
  have hfixed : LinearCharacterGalois.coefficient sigma beta0 = beta0 := by
    apply MonoidHom.ext
    intro c
    have hv := E6OriginalCarrierFieldsR38.ratio_fixed beta0 K sigma hfix c
      (hbeta0K (mem_characterField (fun c => (beta0 c : ℂ)) c))
    exact mul_inv_eq_one.mp hv
  have hr := E7DiagonalCarrierReturnsR38.coefficient_return D0 (carrier C gamma) h
    hC0 beta0 alpha Y hYB hYh sigma ell0 hfixed hgen
  change LinearCharacterGalois.coefficient sigma Y =
    (ellD.comp ((QuotientGroup.mk' D).comp (carrier (carrier C gamma) h).subtype)) * Y at hr
  exact hr

/-- In twisted type the same upper character already uses the required D quotient. -/
theorem twisted_lower_return (D C : Subgroup A) [D.Normal] (hCD : C ≤ D)
    (phi h : A) (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (alpha : cyclotomicClosureˣ) (Y : carrier C h →* ℂˣ)
    (hYB : ∀ c : C, Y (Subgroup.inclusion (le_carrier C h) c) = beta c)
    (hYh : Y (generator C h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (K : IntermediateField ℚ ℂ)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure, (z : ℂ) ∈ K → sigma z = z)
    (ellD : A ⧸ D →* ℂˣ)
    (hellPhi : ellD (QuotientGroup.mk' D phi) =
      CyclotomicKummerCocycle.complexRatio alpha sigma) :
    LinearCharacterGalois.coefficient sigma Y =
      (ellD.comp ((QuotientGroup.mk' D).comp (carrier C h).subtype)) * Y := by
  have hfixed : LinearCharacterGalois.coefficient sigma beta = beta := by
    apply MonoidHom.ext
    intro c
    have hv := E6OriginalCarrierFieldsR38.ratio_fixed beta K sigma hfix c
      (hbetaK (mem_characterField (fun c => (beta c : ℂ)) c))
    exact mul_inv_eq_one.mp hv
  exact E7DiagonalCarrierReturnsR38.coefficient_return D C h hCD beta alpha Y hYB hYh
    sigma ellD hfixed (by rw [hh]; exact hellPhi)

end Feit.E6LowerReturnComparisonR38

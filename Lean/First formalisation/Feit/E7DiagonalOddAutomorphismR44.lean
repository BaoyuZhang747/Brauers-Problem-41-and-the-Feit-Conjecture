import Feit.E7DiagonalLangNormR44

/-! The actual diagonal automorphism of the odd intermediate group in
exc:e7-diagonal-pair. The original corrected Lang element supplies the
cyclic power and covariance relations. The resulting homomorphism is
proved bijective using its literal normal restriction and fixed quotient.
No automorphism, corrected power, or quotient-return conclusion is input
to exists_original_automorphism. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7DiagonalOddAutomorphismR44
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicQuotientActionExtension E7DiagonalLangNormR44

variable {N : Type*} [Group N] [Finite N] (b delta : MulAut N) (t : N)

def correctedElement : Ambient b := ⟨t, generatorAut b⟩

def normalMap : normal b →* Ambient b :=
  (SemidirectProduct.inl : N →* Ambient b).comp
    (delta.toMonoidHom.comp (normalEquiv b).symm.toMonoidHom)

variable (hcov : ∀ n : N, delta (b n) = t * b (delta n) * t⁻¹)
    (hpow : correctedElement b t ^ orderOf b = 1)

include hcov in
theorem normal_covariance :
    (normalMap b delta).comp (conjugationAction (normal b) (generatorElement b)).toMonoidHom =
      (MulAut.conj (correctedElement b t)).toMonoidHom.comp (normalMap b delta) := by
  apply MonoidHom.ext
  intro n
  obtain ⟨n, rfl⟩ := (normalEquiv b).surjective n
  change normalMap b delta
      (conjugationAction (normal b) (generatorElement b) (normalEquiv b n)) = _
  simp only [generatorElement, conjugation_generator]
  apply SemidirectProduct.ext
  · change delta (b n) = (t * b (delta n)) * b (b.symm t⁻¹)
    rw [b.apply_symm_apply]
    exact hcov n
  · change 1 = (generatorAut b * 1) * (generatorAut b)⁻¹
    simp

include hpow in
theorem generator_power :
    correctedElement b t ^ orderOf (QuotientGroup.mk' (normal b) (generatorElement b)) =
      normalMap b delta (powerElement (normal b) (generatorElement b)) := by
  change correctedElement b t ^ orderOf (generator b) = _
  rw [generator_order, powerElement_eq_one, map_one]
  exact hpow

def hom : Ambient b →* Ambient b :=
  extend (normal b) (generatorElement b) (normalMap b delta) (correctedElement b t)
    (normal_covariance b delta t hcov) (generator_spans_top b)
    (generator_power b delta t hpow)

@[simp] theorem hom_inl (n : N) :
    hom b delta t hcov hpow (SemidirectProduct.inl n) = SemidirectProduct.inl (delta n) := by
  exact extend_subgroup (normal b) (generatorElement b) (normalMap b delta)
    (correctedElement b t) (normal_covariance b delta t hcov) (generator_spans_top b)
    (generator_power b delta t hpow) (normalEquiv b n)

@[simp] theorem hom_generator :
    hom b delta t hcov hpow (generatorElement b) = correctedElement b t :=
  extend_generator (normal b) (generatorElement b) (normalMap b delta)
    (correctedElement b t) (normal_covariance b delta t hcov) (generator_spans_top b)
    (generator_power b delta t hpow)

theorem hom_right (x : Ambient b) : (hom b delta t hcov hpow x).right = x.right := by
  have he : (SemidirectProduct.rightHom : Ambient b →* Subgroup.zpowers b).comp
      (hom b delta t hcov hpow) = SemidirectProduct.rightHom := by
    apply CyclicQuotientActionExtension.hom_ext (normal b) (generatorElement b)
      (generator_spans_top b)
    · apply MonoidHom.ext
      intro n
      obtain ⟨n, rfl⟩ := (normalEquiv b).surjective n
      change (hom b delta t hcov hpow (SemidirectProduct.inl n)).right = _
      rw [hom_inl]
      rfl
    · change (hom b delta t hcov hpow (generatorElement b)).right = _
      rw [hom_generator]
      rfl
  exact DFunLike.congr_fun he x

theorem hom_injective : Function.Injective (hom b delta t hcov hpow) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hr : x.right = 1 := by
    rw [← hom_right b delta t hcov hpow x, hx]
    rfl
  have he : x = SemidirectProduct.inl x.left := by
    apply SemidirectProduct.ext
    · rfl
    · exact hr
  have hn : delta x.left = 1 := by
    have h := congrArg (fun y : Ambient b => y.left) hx
    rw [he, hom_inl] at h
    exact h
  have hl : x.left = 1 := delta.injective (hn.trans (map_one delta).symm)
  apply SemidirectProduct.ext
  · exact hl
  · exact hr

def automorphism : MulAut (Ambient b) :=
  MulEquiv.ofBijective (hom b delta t hcov hpow)
    ⟨hom_injective b delta t hcov hpow,
      Finite.surjective_of_injective (hom_injective b delta t hcov hpow)⟩

@[simp] theorem automorphism_inl (n : N) :
    automorphism b delta t hcov hpow (SemidirectProduct.inl n) =
      SemidirectProduct.inl (delta n) := hom_inl b delta t hcov hpow n

theorem automorphism_right (x : Ambient b) :
    (automorphism b delta t hcov hpow x).right = x.right := hom_right b delta t hcov hpow x

theorem normal_map :
    (normal b).map (automorphism b delta t hcov hpow).toMonoidHom = normal b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (automorphism b delta t hcov hpow y).right = 1
    rw [automorphism_right]
    exact hy
  · intro hx
    refine ⟨(automorphism b delta t hcov hpow).symm x, ?_,
      (automorphism b delta t hcov hpow).apply_symm_apply x⟩
    change ((automorphism b delta t hcov hpow).symm x).right = 1
    have hr := automorphism_right b delta t hcov hpow
      ((automorphism b delta t hcov hpow).symm x)
    rw [MulEquiv.apply_symm_apply] at hr
    exact hr.symm.trans hx

theorem quotient_fixed (x : Ambient b) :
    QuotientGroup.mk' (normal b) (automorphism b delta t hcov hpow x) =
      QuotientGroup.mk' (normal b) x := by
  apply (quotientEquiv b).injective
  exact automorphism_right b delta t hcov hpow x

/-- The source Lang/fixed-point data produce the actual diagonal lift on
N semidirect its odd field subgroup. The same t and x are retained. -/
theorem exists_original_automorphism
    {X : Type*} [Group X] (F : X →* X) (m : ℕ) (hm : Odd m)
    (i : N →* X) (hi : Function.Injective i) (x : X) (z : N)
    (horder : orderOf b = m) (hb : ∀ n, i (b n) = F (i n))
    (hdelta : ∀ n, i (delta n) = x * i n * x⁻¹)
    (hfixed : ∀ y : X, F^[m] y = y → ∃ n : N, i n = y)
    (hz : i z ∈ Subgroup.center X) (hz2 : (i z) ^ 2 = 1)
    (hFz : F (i z) = i z) (hLang : x⁻¹ * F^[m] x = i z) :
    ∃ t : N, i t = LangNormCarrier.lift F x ∧
      ∃ j : MulAut (Ambient b),
        (normal b).map j.toMonoidHom = normal b ∧
        (∀ y, QuotientGroup.mk' (normal b) (j y) = QuotientGroup.mk' (normal b) y) ∧
        (∀ n, j (SemidirectProduct.inl n) = SemidirectProduct.inl (delta n)) ∧
        j (generatorElement b) = correctedElement b (t * z) := by
  obtain ⟨t, ht, hnorm, hcov⟩ := E7DiagonalLangNormR44.exists_original_corrected
    F m x (i z) i hi b delta z rfl hb hdelta hfixed hz hz2 hFz hLang hm
  have hp : correctedElement b (t * z) ^ orderOf b = 1 := by
    rw [horder]
    apply SemidirectProduct.ext
    · apply hi
      change i (correctedElement b (t * z) ^ m).left = i 1
      rw [map_one]
      exact (LangNormCarrier.semidirect_power_left F (Subgroup.zpowers b).subtype
        i (generatorAut b) hb (t * z) m).trans hnorm
    · change (SemidirectProduct.rightHom : Ambient b →* Subgroup.zpowers b)
        (correctedElement b (t * z) ^ m) = 1
      rw [map_pow]
      apply Subtype.ext
      change b ^ m = 1
      rw [← horder]
      exact pow_orderOf_eq_one b
  exact ⟨t, ht, automorphism b delta (t * z) hcov hp,
    normal_map b delta (t * z) hcov hp,
    quotient_fixed b delta (t * z) hcov hp,
    automorphism_inl b delta (t * z) hcov hp,
    hom_generator b delta (t * z) hcov hp⟩

end Feit.E7DiagonalOddAutomorphismR44

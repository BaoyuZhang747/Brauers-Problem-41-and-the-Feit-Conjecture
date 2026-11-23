import Feit.CyclicNormCarrierLine

/-! The diagonal-field carrier has B=L*Tdelta normalized by h.
Its line is h-invariant even though h need not centralize Tdelta.
Only the quotient by D is cyclic; no cyclicity of the quotient by S is used. -/

noncomputable section
open scoped Pointwise
namespace Feit.E7DiagonalNormalizedCarrierLineR38
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

/-- The actual diagonal carrier intersection and prescribed lower line.
In the manuscript B=L*Tdelta, beta restricts to kappa on L and is trivial
on Tdelta. Normalization and beta-invariance are supplied by those literal
relations; the quotient, power compatibility and line are derived here. -/
theorem exists_line
    (D B : Subgroup A) [D.Normal] (h : A)
    (hBD : B ≤ D) (hn : h ∈ Subgroup.normalizer (B : Set A))
    (hp : h ^ period D h ∈ B)
    (beta : B →* ℂˣ) (c : ℂˣ)
    (hinv : ∀ b : B, ∀ hb : h * (b : A) * h⁻¹ ∈ B,
      beta ⟨h * (b : A) * h⁻¹, hb⟩ = beta b)
    (hpower : c ^ period D h = beta ⟨h ^ period D h, hp⟩) :
    carrier B h ⊓ D = B ∧
    ∃ Y : carrier B h →* ℂˣ,
      (∀ b : B, Y (Subgroup.inclusion (le_carrier B h) b) = beta b) ∧
      Y (generator B h) = c := by
  let H := carrier B h
  have hnormalizer : H ≤ Subgroup.normalizer (B : Set A) :=
    sup_le B.le_normalizer (Subgroup.zpowers_le.mpr hn)
  letI : (B.subgroupOf H).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hnormalizer
  have hform (x : H) : ∃ b : B, ∃ z : ℤ, (b : A) * h ^ z = x := by
    have hx := x.property
    change (x : A) ∈ (B ⊔ Subgroup.zpowers h : Subgroup A) at hx
    rw [← SetLike.mem_coe,
      Subgroup.coe_mul_of_right_le_normalizer_left B (Subgroup.zpowers h)
        (Subgroup.zpowers_le.mpr hn)] at hx
    obtain ⟨b, hb, t, ht, he⟩ := hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    exact ⟨⟨b, hb⟩, z, he⟩
  have hinter : H ⊓ D = B := by
    apply le_antisymm
    · intro x hx
      obtain ⟨b, z, he⟩ := hform ⟨x, hx.1⟩
      change (b : A) * h ^ z = x at he
      have hq : QuotientGroup.mk' D h ^ z = 1 := by
        have heq := congrArg (QuotientGroup.mk' D) he
        have hb : QuotientGroup.mk' D (b : A) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hBD b.property)
        have hxD : QuotientGroup.mk' D x = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hx.2
        simpa only [map_mul, map_zpow, hb, one_mul, hxD] using heq
      obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hq
      have hz : h ^ z ∈ B := by
        rw [hk, zpow_mul, zpow_natCast]
        exact B.zpow_mem hp k
      rw [← he]
      exact B.mul_mem b.property hz
    · exact le_inf (le_carrier B h) hBD
  let hH : H := generator B h
  have horder : orderOf (QuotientGroup.mk' (B.subgroupOf H) hH) = period D h := by
    apply orderOf_eq_orderOf_iff.mpr
    intro k
    constructor
    · intro hk
      have hb : hH ^ k ∈ B.subgroupOf H :=
        (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' (B.subgroupOf H) (hH ^ k) = 1
          simpa only [map_pow] using hk)
      have hd : h ^ k ∈ D := hBD hb
      have he : QuotientGroup.mk' D (h ^ k) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hd
      simpa only [map_pow] using he
    · intro hk
      have hd : h ^ k ∈ D :=
        (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' D (h ^ k) = 1
          simpa only [map_pow] using hk)
      have hb : h ^ k ∈ B := hinter.le
        ⟨H.pow_mem (generator_mem B h) k, hd⟩
      have he : QuotientGroup.mk' (B.subgroupOf H) (hH ^ k) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (show hH ^ k ∈ B.subgroupOf H from hb)
      simpa only [map_pow] using he
  have hgen : Subgroup.zpowers (QuotientGroup.mk' (B.subgroupOf H) hH) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (B.subgroupOf H) q
    obtain ⟨b, z, he⟩ := hform x
    let bH : H := Subgroup.inclusion (le_carrier B h) b
    have heH : bH * hH ^ z = x := Subtype.ext he
    have hb : QuotientGroup.mk' (B.subgroupOf H) bH = 1 :=
      (QuotientGroup.eq_one_iff _).mpr b.property
    refine ⟨z, ?_⟩
    have heq := congrArg (QuotientGroup.mk' (B.subgroupOf H)) heH
    simpa only [map_mul, map_zpow, hb, one_mul] using heq
  let betaH : B.subgroupOf H →* ℂˣ :=
    beta.comp (Subgroup.subgroupOfEquivOfLe (le_carrier B h)).toMonoidHom
  have hconj : betaH.comp (conjugationAction (B.subgroupOf H) hH).toMonoidHom =
      (MulAut.conj c).toMonoidHom.comp betaH := by
    apply MonoidHom.ext
    intro b
    let b0 : B := ⟨((b : H) : A), b.property⟩
    have hb0 : h * (b0 : A) * h⁻¹ ∈ B :=
      ((conjugationAction (B.subgroupOf H) hH) b).property
    have heval : betaH ((conjugationAction (B.subgroupOf H) hH) b) =
        beta ⟨h * (b0 : A) * h⁻¹, hb0⟩ := rfl
    have heval0 : betaH b = beta b0 := rfl
    change betaH ((conjugationAction (B.subgroupOf H) hH) b) =
      c * betaH b * c⁻¹
    rw [heval, heval0, hinv b0 hb0]
    simp only [mul_comm c, mul_assoc, inv_mul_cancel, mul_one]
  have hpow : c ^ orderOf (QuotientGroup.mk' (B.subgroupOf H) hH) =
      betaH (CyclicQuotientActionExtension.powerElement (B.subgroupOf H) hH) := by
    rw [horder, hpower]
    apply congrArg beta
    apply Subtype.ext
    change h ^ period D h = h ^ orderOf (QuotientGroup.mk' (B.subgroupOf H) hH)
    rw [horder]
  let Y := CyclicQuotientActionExtension.extend (B.subgroupOf H) hH betaH c
    hconj hgen hpow
  refine ⟨hinter, Y, ?_, ?_⟩
  · intro b
    exact CyclicQuotientActionExtension.extend_subgroup _ _ _ _ _ _ _
      ((Subgroup.subgroupOfEquivOfLe (le_carrier B h)).symm b)
  · exact CyclicQuotientActionExtension.extend_generator _ _ _ _ _ _ _

end Feit.E7DiagonalNormalizedCarrierLineR38

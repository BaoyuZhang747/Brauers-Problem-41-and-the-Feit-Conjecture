import Feit.LangCarrierGeometryR11

/-! The original odd-E7 Lang correction lands in the SAME simply-connected
image. The connected group C need not be abelian or have perfect fixed points.
Its actual fixed-point lift to N and the commuting projection equation supply
the containment; neither lower containment nor the desired field coset is an
input. Lang existence and the algebraic construction of that lift remain
precisely disclosed original geometric/source obligations. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7OddSameLangSourceGeometryR54
open EndomorphismFixedPeriodR11 LangCarrierGeometryR11

variable {X N : Type*} [Group X] [Group N]
  (sigma : X →* X) (r : ℕ) (hr : 0 < r)

/-- The image of the actual cover projection in the actual cyclic ambient. -/
def sourceImage (pi : N →* fixed sigma r) : Subgroup (Ambient sigma r hr) :=
  (SemidirectProduct.inl.comp pi).range

theorem sourceImage_le_normal (pi : N →* fixed sigma r) :
    sourceImage sigma r hr pi ≤ normal sigma r hr := by
  rintro _ ⟨z, rfl⟩
  change (SemidirectProduct.inl (pi z) : Ambient sigma r hr).right = 1
  rfl

variable (C LP : Subgroup X) [IsMulCommutative LP]
  (hLP : ∀ l : LP, sigma l.val = l.val)
  (n : LP) (b : X) (hb : b ∈ C)
  (hLang : b⁻¹ * sigma^[r] b = (n.val)⁻¹)
  (pi : N →* fixed sigma r)
  (liftC : (C ⊓ fixed sigma r : Subgroup X) →* N)
  (hprojection : ∀ z : (C ⊓ fixed sigma r : Subgroup X),
    pi (liftC z) = Subgroup.inclusion inf_le_right z)

include hb hprojection in
theorem lower_le_sourceImage (hLC : LP ≤ C) :
    lower sigma r hr LP hLP n b hLang ≤ sourceImage sigma r hr pi := by
  rintro _ ⟨l, rfl⟩
  let z : (C ⊓ fixed sigma r : Subgroup X) :=
    ⟨b * l.val * b⁻¹,
      C.mul_mem (C.mul_mem hb (hLC l.property)) (C.inv_mem hb),
      (conjugateFixed sigma r LP hLP n b hLang l).property⟩
  refine ⟨liftC z, ?_⟩
  change SemidirectProduct.inl (pi (liftC z)) =
    SemidirectProduct.inl (conjugateFixed sigma r LP hLP n b hLang l)
  exact congrArg SemidirectProduct.inl (hprojection z)

include hb hprojection in
theorem correction_mem_sourceImage
    (hstable : ∀ c : C, sigma (c : X) ∈ C) :
    element sigma r hr LP hLP n b hLang *
        (SemidirectProduct.inr
          (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr)))⁻¹ ∈
      sourceImage sigma r hr pi := by
  let h := element sigma r hr LP hLP n b hLang
  let z : (C ⊓ fixed sigma r : Subgroup X) :=
    ⟨h.left.val, C.mul_mem hb (C.inv_mem (hstable ⟨b, hb⟩)), h.left.property⟩
  have he : h * (SemidirectProduct.inr
      (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr)))⁻¹ =
      SemidirectProduct.inl h.left :=
    mul_inv_eq_iff_eq_mul.mpr (SemidirectProduct.mk_eq_inl_mul_inr _ _)
  change h * _ ∈ _
  rw [he]
  refine ⟨liftC z, ?_⟩
  change SemidirectProduct.inl (pi (liftC z)) = SemidirectProduct.inl h.left
  exact congrArg SemidirectProduct.inl (hprojection z)

include hb hprojection in
theorem corrected_source_coset
    [hNormal : (sourceImage sigma r hr pi).Normal]
    (hstable : ∀ c : C, sigma (c : X) ∈ C) :
    QuotientGroup.mk' (sourceImage sigma r hr pi)
        (element sigma r hr LP hLP n b hLang) =
      QuotientGroup.mk' (sourceImage sigma r hr pi)
        (SemidirectProduct.inr
          (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  simpa only [div_eq_mul_inv] using
    correction_mem_sourceImage sigma r hr C LP hLP n b hb hLang pi liftC hprojection hstable

end Feit.E7OddSameLangSourceGeometryR54

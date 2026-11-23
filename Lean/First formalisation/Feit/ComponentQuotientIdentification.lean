import Feit.OuterActions
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Identifying the actual normal image after an ambient quotient

The quotient image of the normal subgroup is identified with the original
component group using the two actual surjections and equality of their
kernels. The representative and conjugation formulas are proved, so this
identification can transport the prescribed character and action image.
-/

noncomputable section

namespace Feit.ComponentQuotientIdentification

variable {Ω Q N : Type*} [Group Ω] [Group Q] [Group N]
  (B : Subgroup Ω) (q : Ω →* Q) (f : B →* N) (hf : Function.Surjective f)
  (hker : (q.subgroupMap B).ker = f.ker)

/-- The first-isomorphism identification of the literal image of B with N. -/
def imageEquiv : B.map q ≃* N :=
  (QuotientGroup.quotientKerEquivOfSurjective (q.subgroupMap B)
    (q.subgroupMap_surjective B)).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf))

@[simp]
theorem imageEquiv_apply (b : B) : imageEquiv B q f hf hker (q.subgroupMap B b) = f b := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (q.subgroupMap B)
    (q.subgroupMap_surjective B)
  have he : e (QuotientGroup.mk' (q.subgroupMap B).ker b) = q.subgroupMap B b := rfl
  change (QuotientGroup.quotientKerEquivOfSurjective f hf)
    (QuotientGroup.quotientMulEquivOfEq hker (e.symm (q.subgroupMap B b))) = _
  rw [← he, e.symm_apply_apply]
  rfl

variable [B.Normal] [(B.map q).Normal]

/-- Conjugation commutes with the actual normal-image map. -/
theorem subgroupMap_conjugation (g : Ω) (b : B) :
    q.subgroupMap B (conjugationAction B g b) =
      conjugationAction (B.map q) (q g) (q.subgroupMap B b) := by
  apply Subtype.ext
  change q (g * (b : Ω) * g⁻¹) = q g * q (b : Ω) * (q g)⁻¹
  simp only [map_mul, map_inv]

/-- The identification respects the original conjugation on representatives. -/
theorem imageEquiv_conjugation (g : Ω) (b : B) :
    imageEquiv B q f hf hker
      (conjugationAction (B.map q) (q g) (q.subgroupMap B b)) =
        f (conjugationAction B g b) := by
  rw [← subgroupMap_conjugation, imageEquiv_apply]

end Feit.ComponentQuotientIdentification

namespace Feit.ComponentQuotientIdentification

variable {Ω N : Type*} [Group Ω] [Group N] (B : Subgroup Ω) (f : B →* N)

/-- The kernel embedded in the ambient group, before taking its actual quotient. -/
def embeddedKernel : Subgroup Ω := f.ker.map B.subtype

theorem embeddedKernel_le : embeddedKernel B f ≤ B := by
  rintro x ⟨b, hb, rfl⟩
  exact b.property

variable [(embeddedKernel B f).Normal]

/-- The ambient quotient kills exactly the kernel of the prescribed normal map. -/
theorem quotient_image_kernel :
    ((QuotientGroup.mk' (embeddedKernel B f)).subgroupMap B).ker = f.ker := by
  rw [B.ker_subgroupMap, QuotientGroup.ker_mk']
  change (f.ker.map B.subtype).comap B.subtype = f.ker
  exact Subgroup.comap_map_eq_self_of_injective B.subtype_injective f.ker

/-- The concrete normal subgroup of the quotient is the prescribed N. -/
def quotientNormalEquiv (hf : Function.Surjective f) :
    B.map (QuotientGroup.mk' (embeddedKernel B f)) ≃* N :=
  imageEquiv B (QuotientGroup.mk' (embeddedKernel B f)) f hf (quotient_image_kernel B f)

@[simp]
theorem quotientNormalEquiv_mk (hf : Function.Surjective f) (b : B) :
    quotientNormalEquiv B f hf
      ((QuotientGroup.mk' (embeddedKernel B f)).subgroupMap B b) = f b :=
  imageEquiv_apply B _ f hf _ b

end Feit.ComponentQuotientIdentification

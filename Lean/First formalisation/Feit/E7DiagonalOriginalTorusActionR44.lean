import Feit.E7DiagonalTorusSeparationR44
import Feit.E7DiagonalE6DerivedR44

/-! The original corrected field element acts on the same diagonal torus
by positive Frobenius. Both b and Fp(b) lie in the same E6, which centralizes
that torus. This supplies the actual torus action required by SameLang;
the corrected generator's action is not a premise. -/

noncomputable section
namespace Feit.E7DiagonalOriginalTorusActionR44
open EndomorphismFixedPeriodR11 LangCarrierGeometryR11

variable {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r)
  (T0 : Subgroup X) (hT : T0 ≤ fixed sigma r)

local notation "I" => Ambient sigma r hr

def torusMap : T0 →* I :=
  SemidirectProduct.inl.comp (Subgroup.inclusion hT)

theorem torusMap_injective : Function.Injective (torusMap sigma r hr T0 hT) :=
  SemidirectProduct.inl_injective.comp (Subgroup.inclusion_injective hT)

def torus : Subgroup I := (torusMap sigma r hr T0 hT).range

def torusEquiv : T0 ≃* torus sigma r hr T0 hT :=
  MonoidHom.ofInjective (torusMap_injective sigma r hr T0 hT)

def fieldAction (theta : MulAut T0) : MulAut (torus sigma r hr T0 hT) :=
  (torusEquiv sigma r hr T0 hT).symm.trans
    (theta.trans (torusEquiv sigma r hr T0 hT))

variable (C : Subgroup X) (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (L0 : Subgroup X) [IsMulCommutative L0]
  (hL0 : ∀ l : L0, sigma l.val = l.val) (n : L0) (b : X) (hb : b ∈ C)
  (hLang : b⁻¹ * sigma^[r] b = (n.val)⁻¹)

include hstable hcentral hb in
theorem corrected_field_action (theta : MulAut T0)
    (htheta : ∀ t : T0, (theta t : X) = sigma (t : X))
    (t : torus sigma r hr T0 hT) :
    (fieldAction sigma r hr T0 hT theta t : I) =
      element sigma r hr L0 hL0 n b hLang * (t : I) *
        (element sigma r hr L0 hL0 n b hLang)⁻¹ := by
  let e := torusEquiv sigma r hr T0 hT
  obtain ⟨t, rfl⟩ := e.surjective t
  have he : fieldAction sigma r hr T0 hT theta (e t) = e (theta t) := by
    simp only [fieldAction, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, e]
  rw [he]
  apply Eq.symm
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · apply Subtype.ext
    change (b * (sigma b)⁻¹) * sigma (t : X) =
      (theta t : X) * (b * (sigma b)⁻¹)
    rw [← htheta]
    exact (hcentral ⟨b * (sigma b)⁻¹,
      C.mul_mem hb (C.inv_mem (hstable ⟨b, hb⟩))⟩ (theta t)).eq
  · change CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr) * 1 =
      1 * CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr)
    simp

theorem torus_le_normal : torus sigma r hr T0 hT ≤ normal sigma r hr := by
  rintro _ ⟨t, rfl⟩
  change (SemidirectProduct.inl (Subgroup.inclusion hT t) : I).right = 1
  rfl

include hcentral hb in
theorem conjugate_lower_commutes (hLC : L0 ≤ C)
    (l : lower sigma r hr L0 hL0 n b hLang) (t : torus sigma r hr T0 hT) :
    Commute (l : I) (t : I) := by
  obtain ⟨l, hl⟩ := l.property
  obtain ⟨t, ht⟩ := t.property
  rw [← hl, ← ht]
  apply Commute.map _ SemidirectProduct.inl
  apply Subtype.ext
  exact (hcentral ⟨b * l.val * b⁻¹,
    C.mul_mem (C.mul_mem hb (hLC l.property)) (C.inv_mem hb)⟩ t).eq

end Feit.E7DiagonalOriginalTorusActionR44

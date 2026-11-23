import Feit.CharacterExtensionPreimage

/-! The actual common quotient A/N = H/(N intersection H) for cyclic joining. -/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
  (hcover : N ⊔ H = ⊤)

include hcover in
theorem quotientProjection_surjective :
    Function.Surjective ((QuotientGroup.mk' N).comp H.subtype) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  have ha : a ∈ N ⊔ H := by rw [hcover]; trivial
  obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ha
  refine ⟨⟨h, hh⟩, ?_⟩
  change QuotientGroup.mk' N h = QuotientGroup.mk' N (n * h)
  have hqn : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
  rw [map_mul, hqn, one_mul]

theorem quotientProjection_kernel :
    ((QuotientGroup.mk' N).comp H.subtype).ker = N.subgroupOf H := by
  ext h
  exact QuotientGroup.eq_one_iff (h : A)

/-- The canonical common-quotient isomorphism from the actual subgroup H. -/
def commonQuotientEquiv : H ⧸ N.subgroupOf H ≃* A ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (quotientProjection_kernel N H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' N).comp H.subtype)
      (quotientProjection_surjective N H hcover))

@[simp] theorem commonQuotientEquiv_mk (h : H) :
    commonQuotientEquiv N H hcover (QuotientGroup.mk' (N.subgroupOf H) h) =
      QuotientGroup.mk' N (h : A) := rfl

theorem commonQuotientEquiv_toHom :
    (commonQuotientEquiv N H hcover).toMonoidHom = quotientInclusion N H := by
  apply MonoidHom.ext
  intro q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) q
  rfl

/-- Full preimages on H are exactly intersections with full preimages on A. -/
theorem commonQuotient_preimage (E : Subgroup (A ⧸ N)) :
    (E.comap (commonQuotientEquiv N H hcover).toMonoidHom).comap
      (QuotientGroup.mk' (N.subgroupOf H)) = (quotientPreimage N E).subgroupOf H := by
  ext h
  rfl

/-- Actual linear characters of the two common-quotient presentations. -/
def commonQuotientLineEquiv : (A ⧸ N →* ℂˣ) ≃* (H ⧸ N.subgroupOf H →* ℂˣ) where
  toFun ℓ := ℓ.comp (commonQuotientEquiv N H hcover).toMonoidHom
  invFun ℓ := ℓ.comp (commonQuotientEquiv N H hcover).symm.toMonoidHom
  left_inv ℓ := by
    apply MonoidHom.ext
    intro q
    exact congrArg ℓ ((commonQuotientEquiv N H hcover).apply_symm_apply q)
  right_inv ℓ := by
    apply MonoidHom.ext
    intro q
    exact congrArg ℓ ((commonQuotientEquiv N H hcover).symm_apply_apply q)
  map_mul' ℓ t := rfl

@[simp] theorem commonQuotientLineEquiv_mk (ℓ : A ⧸ N →* ℂˣ) (h : H) :
    commonQuotientLineEquiv N H hcover ℓ (QuotientGroup.mk' (N.subgroupOf H) h) =
      ℓ (QuotientGroup.mk' N (h : A)) := rfl

end Feit.CharacterExtensions

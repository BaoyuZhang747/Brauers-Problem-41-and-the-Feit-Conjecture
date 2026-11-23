import Feit.E8A4OriginalNormalizerActionR50

/-! The actual intersection of the original X- and T-normalizers maps to
N_G(X)/X. Conjugacy of maximal tori inside the same connected X supplies the
adjustment hypothesis; the natural map and all quotient conclusions are
derived here. This is geometric, with no finite-point normalizer assertion. -/
noncomputable section
namespace Feit.E8A4OriginalNormalizerQuotientR50
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open E8A4OriginalNormalizerActionR50

variable {G : Type*} [Group G] (X T : Subgroup G)

abbrev intersection : Subgroup G := (Subgroup.normalizer (X : Set G)) ⊓ (Subgroup.normalizer (T : Set G))
abbrev intersectionKernel : Subgroup (intersection X T) := X.subgroupOf (intersection X T)
abbrev normalizerKernel : Subgroup (Subgroup.normalizer (X : Set G)) := X.subgroupOf (Subgroup.normalizer (X : Set G))

instance intersectionKernel_normal : (intersectionKernel X T).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer
    (show intersection X T ≤ (Subgroup.normalizer (X : Set G)) from inf_le_left)

instance normalizerKernel_normal : (normalizerKernel X).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (le_refl (Subgroup.normalizer (X : Set G)))

def originalProjection : intersection X T →* (Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X :=
  (QuotientGroup.mk' (normalizerKernel X)).comp (Subgroup.inclusion inf_le_left)

theorem original_projection_kernel : (originalProjection X T).ker = intersectionKernel X T := by
  apply Subgroup.ext
  intro h
  change QuotientGroup.mk' (normalizerKernel X) ⟨h.val, h.property.1⟩ = 1 ↔ h.val ∈ X
  exact QuotientGroup.eq_one_iff _

/-- The raw geometric assertion is only an X-adjustment into N_G(T). -/
theorem original_projection_surjective
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G))) :
    Function.Surjective (originalProjection X T) := by
  intro y
  obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective (normalizerKernel X) y
  obtain ⟨x, hx, hxt⟩ := hadjust n.val n.property
  let xN : (Subgroup.normalizer (X : Set G)) := ⟨x, X.le_normalizer hx⟩
  let h : intersection X T := ⟨x * n.val,
    ⟨(Subgroup.normalizer (X : Set G)).mul_mem (X.le_normalizer hx) n.property, hxt⟩⟩
  refine ⟨h, ?_⟩
  change QuotientGroup.mk' (normalizerKernel X) (xN * n) =
    QuotientGroup.mk' (normalizerKernel X) n
  have hxN : QuotientGroup.mk' (normalizerKernel X) xN = 1 :=
    (QuotientGroup.eq_one_iff xN).mpr hx
  rw [map_mul, hxN, one_mul]

def originalGeometricQuotientEquiv
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G))) :
    intersection X T ⧸ intersectionKernel X T ≃* (Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X :=
  (QuotientGroup.quotientMulEquivOfEq (original_projection_kernel X T).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (originalProjection X T)
      (original_projection_surjective X T hadjust))

theorem original_geometric_quotient_mk
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G)))
    (h : intersection X T) :
    originalGeometricQuotientEquiv X T hadjust
        (QuotientGroup.mk' (intersectionKernel X T) h) =
      QuotientGroup.mk' (normalizerKernel X) ⟨h.val, h.property.1⟩ := rfl

variable (S : Source (intersectionKernel X T))

def originalNormalizerEquiv
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G)))
    (w : intersection X T) (hw : S.rootAction w = quarterTurn.toEquiv) :
    (Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X ≃* TypeA4PairSignedStabilizerR20.glueSymmetries :=
  (originalGeometricQuotientEquiv X T hadjust).symm.trans (S.originalQuotientEquiv w hw)

theorem original_normalizer_card
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G)))
    (w : intersection X T) (hw : S.rootAction w = quarterTurn.toEquiv) :
    Nat.card ((Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X) = 4 := by
  exact (Nat.card_congr (originalNormalizerEquiv X T S hadjust w hw).toEquiv).trans
    TypeA4PairSignedStabilizerR20.glueSymmetries_card

theorem original_normalizer_cyclic
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G)))
    (w : intersection X T) (hw : S.rootAction w = quarterTurn.toEquiv) :
    IsCyclic ((Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X) :=
  (originalNormalizerEquiv X T S hadjust w hw).isCyclic.mpr
    TypeA4PairSignedStabilizerR20.glueSymmetries_cyclic

theorem original_every_representative_generates
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G)))
    (w : intersection X T) (hw : S.rootAction w = quarterTurn.toEquiv) :
    ∀ y : (Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X, ∃ n : ℕ,
      y = (QuotientGroup.mk' (normalizerKernel X) ⟨w.val, w.property.1⟩) ^ n := by
  intro y
  obtain ⟨z, rfl⟩ := (originalGeometricQuotientEquiv X T hadjust).surjective y
  obtain ⟨n, rfl⟩ := S.original_every_lift_generates w hw z
  exact ⟨n, by rw [map_pow, original_geometric_quotient_mk]⟩

theorem original_every_representative_order
    (hadjust : ∀ n : G, n ∈ (Subgroup.normalizer (X : Set G)) → ∃ x ∈ X, x * n ∈ (Subgroup.normalizer (T : Set G)))
    (w : intersection X T) (hw : S.rootAction w = quarterTurn.toEquiv) :
    orderOf (QuotientGroup.mk' (normalizerKernel X) ⟨w.val, w.property.1⟩) = 4 := by
  have h := (originalGeometricQuotientEquiv X T hadjust).orderOf_eq
    (QuotientGroup.mk' (intersectionKernel X T) w)
  rw [original_geometric_quotient_mk] at h
  exact h.trans (S.original_every_lift_order w hw)

set_option pp.maxSteps 20000 in
#check originalProjection
set_option pp.maxSteps 20000 in
#check original_projection_kernel
set_option pp.maxSteps 20000 in
#check original_projection_surjective
set_option pp.maxSteps 20000 in
#check originalGeometricQuotientEquiv
set_option pp.maxSteps 20000 in
#check original_geometric_quotient_mk
set_option pp.maxSteps 20000 in
#check originalNormalizerEquiv
set_option pp.maxSteps 20000 in
#check original_normalizer_card
set_option pp.maxSteps 20000 in
#check original_normalizer_cyclic
set_option pp.maxSteps 20000 in
#check original_every_representative_generates
set_option pp.maxSteps 20000 in
#check original_every_representative_order
end Feit.E8A4OriginalNormalizerQuotientR50

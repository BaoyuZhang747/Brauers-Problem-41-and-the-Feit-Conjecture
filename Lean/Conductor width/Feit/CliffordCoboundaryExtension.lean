import Feit.CliffordHom
import Feit.ProjectiveObstruction

/-! An actual cochain trivializing a Clifford factor constructs a genuine
representation on the original vector space, with literal normal restriction. -/

noncomputable section
namespace Feit.CliffordHom.Extension

open ProjectiveCochains ProjectiveObstruction

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N V}
  (P : CliffordHom.Extension N ρ) (b : G ⧸ N → Kˣ)
  (hb : P.factor = coboundary b)

include P hb in
theorem cochain_one : b 1 = 1 := by
  have h := P.normalized.1 1
  rw [hb] at h
  simpa [coboundary] using h

/-- Divide the projective operators by their actual trivializing cochain. -/
def untwist : Representation K G V where
  toFun g := ((b (QuotientGroup.mk' N g) : K)⁻¹) • (P.projective g).toLinearMap
  map_one' := by
    ext v
    simp [cochain_one P b hb]
  map_mul' g h := by
    ext v
    change ((b (QuotientGroup.mk' N (g * h)) : K)⁻¹) • P.projective (g * h) v =
      ((b (QuotientGroup.mk' N g) : K)⁻¹) •
        P.projective g (((b (QuotientGroup.mk' N h) : K)⁻¹) • P.projective h v)
    rw [map_smul, P.mul]
    simp only [smul_smul, map_mul]
    congr 1
    have hu : (b (QuotientGroup.mk' N g * QuotientGroup.mk' N h))⁻¹ =
        (b (QuotientGroup.mk' N g))⁻¹ * (b (QuotientGroup.mk' N h))⁻¹ *
          P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) := by
      rw [hb]
      simp [coboundary, div_eq_mul_inv, mul_assoc, mul_left_comm]
    simpa only [Units.val_inv_eq_inv_val, Units.val_mul, mul_assoc] using congrArg Units.val hu

@[simp] theorem untwist_normal (n : N) : untwist P b hb (n : G) = ρ n := by
  ext v
  have hn : QuotientGroup.mk' N (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.property
  change ((b (QuotientGroup.mk' N (n : G)) : K)⁻¹) • P.projective (n : G) v = ρ n v
  rw [hn, cochain_one P b hb, P.normal]
  simp

theorem untwist_comp : (untwist P b hb).comp N.subtype = ρ := by
  ext n v
  exact LinearMap.congr_fun (untwist_normal P b hb n) v

theorem exists_representation_of_coboundary (h : IsCoboundary P.factor) :
    ∃ σ : Representation K G V, σ.comp N.subtype = ρ := by
  obtain ⟨b, hb⟩ := h
  exact ⟨untwist P b hb, untwist_comp P b hb⟩

end Feit.CliffordHom.Extension

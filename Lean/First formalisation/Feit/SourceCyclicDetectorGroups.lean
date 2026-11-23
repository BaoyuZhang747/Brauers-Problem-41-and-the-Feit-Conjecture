import Feit.CyclicSemidirectDetectorGeometry

/-! Source order data determines the literal detector subgroups. Positivity
of both order factors is derived from the finite ambient group; no cardinality,
normality or complement conclusion is an input. -/

noncomputable section
namespace Feit.SourceCyclicDetectorGroups

open CyclicSemidirectDetectorGeometry

variable {A : Type*} [Group A] [Finite A]

theorem factors_pos (φ : A) {F m : ℕ} (ho : orderOf φ = F * m) :
    0 < F ∧ 0 < m := by
  have h : 0 < F * m := ho ▸ orderOf_pos φ
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

theorem complement_card (φ : A) {F m : ℕ} (ho : orderOf φ = F * m) :
    Nat.card (CyclicSemidirectDetectorGeometry.complement φ m) = F :=
  CyclicSemidirectDetectorGeometry.complement_card φ (factors_pos φ ho).2 ho

variable (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))

include hsplit

theorem overgroup_complement {F m : ℕ} (ho : orderOf φ = F * m)
    (hcop : F.Coprime m) :
    (overgroup N φ F).IsComplement' (CyclicSemidirectDetectorGeometry.complement φ m) :=
  CyclicSemidirectDetectorGeometry.overgroup_complement N φ hsplit
    (factors_pos φ ho).1 (factors_pos φ ho).2 ho hcop

theorem quotient_card {F m : ℕ} (ho : orderOf φ = F * m) (hcop : F.Coprime m) :
    letI := overgroup_normal N φ hsplit F
    Nat.card (A ⧸ overgroup N φ F) = F :=
  CyclicSemidirectDetectorGeometry.quotient_card N φ hsplit
    (factors_pos φ ho).1 (factors_pos φ ho).2 ho hcop

theorem prime_power_geometry {p a m : ℕ} (hp : p.Prime)
    (ho : orderOf φ = p ^ a * m) (hpm : ¬ p ∣ m) :
    letI := overgroup_normal N φ hsplit (p ^ a)
    (overgroup N φ (p ^ a)).IsComplement' (CyclicSemidirectDetectorGeometry.complement φ m) ∧
      Nat.card (CyclicSemidirectDetectorGeometry.complement φ m) = p ^ a ∧
      Nat.card (A ⧸ overgroup N φ (p ^ a)) = p ^ a ∧
      IsPGroup p (CyclicSemidirectDetectorGeometry.complement φ m) ∧
      IsPGroup p (A ⧸ overgroup N φ (p ^ a)) := by
  let := overgroup_normal N φ hsplit (p ^ a)
  have hcop := (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
  exact ⟨overgroup_complement N φ hsplit ho hcop, complement_card φ ho,
    quotient_card N φ hsplit ho hcop,
    CyclicSemidirectDetectorGeometry.complement_isPGroup φ hp (factors_pos φ ho).2 ho,
    CyclicSemidirectDetectorGeometry.quotient_isPGroup N φ hsplit hp
      (factors_pos φ ho).2 ho hpm⟩

end Feit.SourceCyclicDetectorGroups

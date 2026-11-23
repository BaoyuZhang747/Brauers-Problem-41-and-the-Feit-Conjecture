import Feit.SupplementProjectiveExtensionR13

/-! The actual transversal extension inherits the same supplement return
cochain. The coefficient map is an explicit homomorphism; this does not apply
a cyclotomic automorphism to arbitrary complex coefficients. -/
noncomputable section
namespace Feit.SupplementProjectiveReturnR13
open SupplementProjectiveExtensionR13

variable {A B C Z : Type*} [Group A] [Group B] [Group C] [CommGroup Z]
  (N H : Subgroup A) [N.Normal]
  (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A))
  (ρ : N →* B) (u : H → B) (ρ' : N →* C) (u' : H → C)
  (φ : B →* C) (ι : Z →* C) (v : (A ⧸ N) → Z) (t : C)

/-- One normal intertwiner and one supplement return equation give the same
cochain on the entire original ambient group. -/
theorem extend_return
    (hcentral : ∀ (z : Z) (n : N), Commute (ι z) (ρ' n))
    (hnormal : ∀ n : N, t * φ (ρ n) = ρ' n * t)
    (hsupp : ∀ h : H, t * φ (u h) =
      ι (v (QuotientGroup.mk' N (h : A))) * u' h * t)
    (a : A) :
    t * φ (extend N H cover ρ u a) =
      ι (v (QuotientGroup.mk' N a)) * extend N H cover ρ' u' a * t := by
  let n := CommonLift.normalPart N H cover a
  let s := CommonLift.representative N H cover (QuotientGroup.mk' N a)
  have hs : QuotientGroup.mk' N (s : A) = QuotientGroup.mk' N a :=
    CommonLift.representative_quotient N H cover _
  change t * φ (ρ n * u s) = ι (v (QuotientGroup.mk' N a)) * (ρ' n * u' s) * t
  rw [map_mul]
  calc
    t * (φ (ρ n) * φ (u s)) = (ρ' n * t) * φ (u s) := by
      rw [← mul_assoc, hnormal]
    _ = ρ' n * (t * φ (u s)) := mul_assoc _ _ _
    _ = ρ' n * (ι (v (QuotientGroup.mk' N a)) * u' s * t) := by
      rw [hsupp, hs]
    _ = (ρ' n * ι (v (QuotientGroup.mk' N a))) * (u' s * t) := by
      simp only [mul_assoc]
    _ = (ι (v (QuotientGroup.mk' N a)) * ρ' n) * (u' s * t) := by
      rw [← (hcentral _ _).eq]
    _ = ι (v (QuotientGroup.mk' N a)) * (ρ' n * u' s) * t := by
      simp only [mul_assoc]

end Feit.SupplementProjectiveReturnR13

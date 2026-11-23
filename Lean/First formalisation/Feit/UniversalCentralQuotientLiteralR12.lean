import Feit.UniversalCentralQuotientAutomorphismsR12

/-! The literal U/K instance of the quotient-automorphism theorem.
Normality of K is derived from its stated centrality; the right-hand
subgroup consists exactly of automorphisms whose unique U lifts preserve K. -/
noncomputable section
namespace Feit.UniversalCentralQuotientLiteralR12
open UniversalCentralQuotientAutomorphismsR12

universe u
variable {U S : Type u} [Group U] [Group S]
  (C : UniversalPerfectCentralCover U S) (K : Subgroup U)
  (hK : K ≤ Subgroup.center U)

include hK in
theorem centralNormal : K.Normal := by
  constructor
  intro a ha b
  have he : b * a * b⁻¹ = a := by
    rw [Subgroup.mem_center_iff.mp (hK ha) b, mul_assoc, mul_inv_cancel, mul_one]
  rw [he]
  exact ha

def stabilizer : Subgroup (MulAut S) :=
  letI := centralNormal K hK
  kernelStabilizer C (QuotientGroup.mk' K)

theorem mem_stabilizer_iff (a : MulAut S) :
    a ∈ stabilizer C K hK ↔ K.map (C.automorphismLift a).toMonoidHom = K := by
  letI := centralNormal K hK
  change a ∈ kernelStabilizer C (QuotientGroup.mk' K) ↔ _
  simpa only [QuotientGroup.ker_mk'] using
    mem_kernelStabilizer_iff C (QuotientGroup.mk' K) a

variable (hS : Subgroup.center S = ⊥)

def quotientAutEquiv :
    letI := centralNormal K hK
    MulAut (U ⧸ K) ≃* stabilizer C K hK := by
  letI := centralNormal K hK
  exact automorphismEquiv C (QuotientGroup.mk' K) hS
    (QuotientGroup.mk'_surjective K) (by simpa only [QuotientGroup.ker_mk'] using hK)

theorem quotientAutEquiv_projection :
    letI := centralNormal K hK
    ∀ (a : MulAut (U ⧸ K)) (u : U),
      QuotientGroup.mk' K (C.automorphismLift
        (quotientAutEquiv C K hK hS a : MulAut S) u) =
        a (QuotientGroup.mk' K u) := by
  letI := centralNormal K hK
  intro a u
  change QuotientGroup.mk' K
    (C.automorphismLift (automorphismHom C (QuotientGroup.mk' K) hS
      (QuotientGroup.mk'_surjective K) (by simpa only [QuotientGroup.ker_mk'] using hK) a) u) = _
  rw [lift_automorphismHom]
  exact (C.overCentralQuotient hS (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K)
    (by simpa only [QuotientGroup.ker_mk'] using hK)).automorphismLift_projection a u

include C hS in
theorem quotient_center :
    letI := centralNormal K hK
    Subgroup.center (U ⧸ K) = (Subgroup.center U).map (QuotientGroup.mk' K) := by
  letI := centralNormal K hK
  exact center_eq_image C (QuotientGroup.mk' K) hS (QuotientGroup.mk'_surjective K)
    (by simpa only [QuotientGroup.ker_mk'] using hK)

end Feit.UniversalCentralQuotientLiteralR12

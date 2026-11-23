import Feit.CarterOppositeCompanionSourceR28
import Feit.CarterOppositeFieldSupportR28
import Feit.CarterOppositionLengthR28
import Feit.CarterRepresentativeDefectR15

/-! Both actual companion products have the original n-support. The first
uses the literal cancellation (n*m inverse)*m=n; the second uses the actual
opposition commutation in the Weyl quotient and its torus defect. The chosen
normalizer section is not assumed multiplicative, and t need not square to 1.
No scalar proportionality or operator commutation is assumed here. -/
noncomputable section
namespace Feit.CarterOppositeCompanionProductsR28
open Representation CoinductionSupport
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionWeylCommutationR28
open CarterOppositionLengthR28 CarterOppositeCompanionSourceR28
open CarterAssociatedSourceSupportInputR28 CarterOppositeFieldSupportR28
open CarterOppositeAssociatedUnitR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support)
  {d e : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (tau : Representation ℂ (C.levi J) (Fin e → ℂ))

private theorem supported_of_same_quotient
    (A : IntertwiningMap (induced C hgeo J hJ rho) (induced C hgeo J hJ tau))
    (a n : D.N)
    (heq : QuotientGroup.mk' (D.B.subgroupOf D.N) a =
      QuotientGroup.mk' (D.B.subgroupOf D.N) n)
    (hA : SupportedBetween C hgeo J J hJ hJ rho tau A (a : G)) :
    SupportedBetween C hgeo J J hJ hJ rho tau A (n : G) := by
  have ht : n⁻¹ * a ∈ D.B.subgroupOf D.N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (D.B.subgroupOf D.N) (n⁻¹ * a) = 1
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  let u : D.T := ⟨((n⁻¹ * a : D.N) : G), ⟨ht, (n⁻¹ * a).property⟩⟩
  let uP : C.parabolic b J :=
    Subgroup.inclusion (CarterRepresentativeDefectR15.torus_le_parabolic C J) u
  have ha : (a : G) = (n : G) * (uP : G) := by
    change (a : G) = (n : G) * ((n : G)⁻¹ * (a : G))
    exact (mul_inv_cancel_left _ _).symm
  intro v x hx
  apply hA v x
  rintro ⟨s, t, h⟩
  apply hx
  refine ⟨s, uP * t, ?_⟩
  simpa only [ha, Subgroup.coe_mul, mul_assoc] using h

variable (longest : StandardLongestChoices C)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  (t : D.W) (ht : C.imageSimple t J = J)

local notation "opp" => opposition C longest J
local notation "v0" => opposition C longest J * t⁻¹

include hJ hminus ht in
private theorem companion_lengths :
    C.coxeter.length (v0 * t) = C.coxeter.length v0 + C.coxeter.length t ∧
    C.coxeter.length (t * v0) = C.coxeter.length t + C.coxeter.length v0 := by
  have hi : C.imageSimple t⁻¹ J = J := by
    simpa only [ht] using CarterLongestConjugationR15.imageSimple_inv C t J
  have hl := length_opposition_mul_add C longest J hJ hminus t⁻¹ hi
  rw [C.coxeter.length_inv] at hl
  have hvt : v0 * t = opp := by group
  have hc : opp * t = t * opp := opposition_commutes C longest J hJ hminus t ht
  have htv : t * v0 = opp := by
    rw [← mul_assoc, ← hc]
    group
  constructor
  · simpa only [hvt] using hl.symm
  · calc
      C.coxeter.length (t * v0) = C.coxeter.length opp := congrArg C.coxeter.length htv
      _ = C.coxeter.length v0 + C.coxeter.length t := hl.symm
      _ = C.coxeter.length t + C.coxeter.length v0 := Nat.add_comm _ _

variable {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C)
  (hinput : AssociatedSourceSupportInput C hgeo hBN hroot)
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)

local notation "R" => induced C hgeo J hJ rho
local notation "Rphi" => induced C hgeo J hJ (F.fieldRho J rho)
local notation "m" => C.lift t
local notation "a0" => n * (C.lift t)⁻¹

include hminus ht hinput hirr hcusp hn in
theorem both_products_supported
    (A : IntertwiningMap R R)
    (hA : SupportedBetween C hgeo J J hJ hJ rho rho A (C.representative t))
    (E : Representation.Equiv Rphi R)
    (hE : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      E.toIntertwiningMap (a0 : G)) :
    SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (E.toIntertwiningMap.comp (fieldConjugate C F hgeo J hJ rho A)) (n : G) ∧
    SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (A.comp E.toIntertwiningMap) (n : G) := by
  have hi := fieldRho_irreducible C F J rho hirr
  have hu := fieldRho_cuspidal C F J rho hcusp
  have hv := companion_image C J longest hJ hminus t ht
  have ha := companion_quotient C J longest n hn t
  have hl := companion_lengths C J hJ longest hminus t ht
  have hphi := fieldConjugate_supported C F hgeo J hJ rho A t hA
  constructor
  · have hs := hinput.additive_support J J J hJ hJ hJ d d d
      (F.fieldRho J rho) (F.fieldRho J rho) rho hi hu hi hu hirr hcusp
      v0 t hv ht hl.1 a0 m ha (C.lift_quotient t)
      E.toIntertwiningMap (fieldConjugate C F hgeo J hJ rho A) hE hphi
    have he : (a0 : G) * (m : G) = (n : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    exact (congrArg (fun z : G => SupportedBetween C hgeo J J hJ hJ
      (F.fieldRho J rho) rho
      (E.toIntertwiningMap.comp (fieldConjugate C F hgeo J hJ rho A)) z) he).mp hs
  · have hs := hinput.additive_support J J J hJ hJ hJ d d d
      (F.fieldRho J rho) rho rho hi hu hirr hcusp hirr hcusp
      t v0 ht hv hl.2 m a0 (C.lift_quotient t) ha A E.toIntertwiningMap hA hE
    have hq : QuotientGroup.mk' (D.B.subgroupOf D.N) (m * a0) =
        QuotientGroup.mk' (D.B.subgroupOf D.N) n := by
      rw [map_mul, C.lift_quotient, ha, hn]
      have hc : opp * t = t * opp := opposition_commutes C longest J hJ hminus t ht
      rw [← mul_assoc, ← hc]
      group
    exact supported_of_same_quotient C hgeo J hJ (F.fieldRho J rho) rho
      (A.comp E.toIntertwiningMap) (m * a0) n hq hs

end Feit.CarterOppositeCompanionProductsR28

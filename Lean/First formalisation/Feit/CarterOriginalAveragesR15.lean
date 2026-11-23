import Feit.CarterOriginalBaseFactProposalsR14
import Feit.InflatedCarterThetaR14

/-! The original Carter subgroup factorizations imply literal raw average
identities. G1/G2 remain explicit old geometric hypotheses; no averaging,
normalized gallery, representative multiplication law or period is assumed. -/
noncomputable section
namespace Feit.CarterOriginalAveragesR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem original_coind_left_invariant (hgeo : StandardLeviSplits C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) (u : C.radical b J) (x : G) :
    f.val ((u : G) * x) = f.val x := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact InflatedCarterThetaR14.coind_left_invariant
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho f u x

theorem full_to_reduced (hG1 : FullToReducedGeometry C)
    (hgeo : StandardLeviSplits C) (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w : D.W)
    (hw : C.imageSimple w J = K) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) (C.representative w) f.val =
      theta (K := ℂ) (C.reducedU K w) (C.representative w) f.val := by
  obtain ⟨hdis, hA, hH, hprod, hconj⟩ := hG1 J K hJ hK w hw
  exact RadicalThetaReductionR14.theta_reduction
    (C.radical b K ⊓ C.inversionU (C.longest * w⁻¹))
    (C.reducedU K w) (C.radical b K) (C.radical b J)
    (C.representative w) hA hH hdis hprod hconj f.val
    (original_coind_left_invariant C hgeo J hJ rho f)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem reduced_comp (hG2 : AdditiveRootProduct C)
    (J K M : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (hM : M ⊆ b.support) (w v : D.W)
    (hv : C.imageSimple v J = K) (hw : C.imageSimple w K = M)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v) :
    (theta (K := k) (M := V) (C.reducedU M w) (C.representative w)).comp
      (theta (C.reducedU K v) (C.representative v)) =
      theta (C.reducedU M (w * v)) (C.representative w * C.representative v) := by
  obtain ⟨hB, hA, hdis, hprod⟩ := hG2 J K M hJ hK hM w v hv hw hlen
  exact theta_comp (C.reducedU M w) (C.reducedU K v) (C.reducedU M (w * v))
    (C.representative w) (C.representative v) hA hB hdis hprod

end Feit.CarterOriginalAveragesR15

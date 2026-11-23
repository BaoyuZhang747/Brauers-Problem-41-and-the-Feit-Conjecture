import Feit.CarterArbitraryMovingThetaR15
import Feit.CarterAdditiveGalleryR15

/-! Actual additive and inverse-factor formulas for full Carter averages on
the original induced space. Intermediate landing and both full-to-reduced
identities are proved on the literal moving carrier. No raw or normalized
operator identity is supplied as an additional premise. -/
noncomputable section
namespace Feit.CarterLiftCompositionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLiftAveragesR15 CarterLiftReductionR15 CarterArbitraryMovingThetaR15
open RadicalAverageTranslationR14 CarterAdditiveGalleryR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C) (hG1 : FullToReducedGeometry C)
  (hG2 : AdditiveRootProduct C)

include hBN hroot hG1 hG2 in
theorem full_comp_lifts (J K M : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (hM : M ⊆ b.support)
    (w v : D.W) (hv : C.imageSimple v J = K) (hw : C.imageSimple w K = M)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v)
    (a₁ a₂ : D.N)
    (ha₁ : QuotientGroup.mk' (D.B.subgroupOf D.N) a₁ = w)
    (ha₂ : QuotientGroup.mk' (D.B.subgroupOf D.N) a₂ = v) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b M) (a₁ : G)
        (theta (K := ℂ) (C.radical b K) (a₂ : G) f.val) =
      theta (K := ℂ) (C.radical b M) ((a₁ * a₂ : D.N) : G) f.val := by
  let rhoK := transportedRho C J K (a₂ : G)
    (inverse_levi_mem C hBN hroot J K v hv a₂ ha₂) rho
  let g : standardInducedSpace C hgeo K hK rhoK :=
    ⟨theta (K := ℂ) (C.radical b K) (a₂ : G) f.val,
      full_theta_mem_lift C hBN hroot hgeo J K hJ hK v hv a₂ ha₂ rho f⟩
  have himage : C.imageSimple (w * v) J = M := by rw [imageSimple_mul, hv, hw]
  have hprod : QuotientGroup.mk' (D.B.subgroupOf D.N) (a₁ * a₂) = w * v := by
    rw [map_mul, ha₁, ha₂]
  have hfirst := full_to_reduced_lift C hBN hG1 hgeo K M hK hM w hw a₁ ha₁ rhoK g
  have hsecond := full_to_reduced_lift C hBN hG1 hgeo J K hJ hK v hv a₂ ha₂ rho f
  have hlast := full_to_reduced_lift C hBN hG1 hgeo J M hJ hM (w * v)
    himage (a₁ * a₂) hprod rho f
  have hred := congrArg (fun F : Module.End ℂ (G → Fin d → ℂ) => F f.val)
    (reduced_comp_lift C hBN hG2 J K M hJ hK hM w v hv hw hlen a₁ ha₁ (a₂ : G))
  calc
    _ = theta (K := ℂ) (C.reducedU M w) (a₁ : G)
        (theta (K := ℂ) (C.radical b K) (a₂ : G) f.val) := hfirst
    _ = theta (K := ℂ) (C.reducedU M w) (a₁ : G)
        (theta (K := ℂ) (C.reducedU K v) (a₂ : G) f.val) := by rw [hsecond]
    _ = theta (K := ℂ) (C.reducedU M (w * v)) ((a₁ * a₂ : D.N) : G) f.val := hred
    _ = _ := hlast.symm

include hBN hroot hG1 hG2 in
theorem full_factor_lifts (J K M : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (hM : M ⊆ b.support)
    (w v : D.W) (hv : C.imageSimple v J = K) (hw : C.imageSimple w K = M)
    (hlen : C.coxeter.length v = C.coxeter.length w + C.coxeter.length (w * v))
    (a₁ a₂ : D.N)
    (ha₁ : QuotientGroup.mk' (D.B.subgroupOf D.N) a₁ = w)
    (ha₂ : QuotientGroup.mk' (D.B.subgroupOf D.N) a₂ = v) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) (a₂ : G) f.val =
      theta (K := ℂ) (C.radical b K) (a₁ : G)⁻¹
        (theta (K := ℂ) (C.radical b M) ((a₁ * a₂ : D.N) : G) f.val) := by
  have himage : C.imageSimple (w * v) J = M := by rw [imageSimple_mul, hv, hw]
  have hinv : C.imageSimple w⁻¹ M = K := by
    rw [← hw]
    exact CarterLongestConjugationR15.imageSimple_inv C w K
  have hlen' : C.coxeter.length (w⁻¹ * (w * v)) =
      C.coxeter.length w⁻¹ + C.coxeter.length (w * v) := by
    rw [inv_mul_cancel_left, C.coxeter.length_inv]
    exact hlen
  have hi : QuotientGroup.mk' (D.B.subgroupOf D.N) a₁⁻¹ = w⁻¹ := by rw [map_inv, ha₁]
  have hp : QuotientGroup.mk' (D.B.subgroupOf D.N) (a₁ * a₂) = w * v := by
    rw [map_mul, ha₁, ha₂]
  have hh := full_comp_lifts C hBN hroot hgeo hG1 hG2 J M K hJ hM hK
    w⁻¹ (w * v) himage hinv hlen' a₁⁻¹ (a₁ * a₂) hi hp rho f
  simpa only [inv_mul_cancel_left, Subgroup.coe_inv] using hh.symm

end Feit.CarterLiftCompositionR15

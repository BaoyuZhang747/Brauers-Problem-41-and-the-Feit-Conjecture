import Feit.CarterProjectiveCompositionR24
import Feit.CarterPositiveRepresentationEquivalenceR17

/-! Raw theta gives an equivalence of the same original induced representations.
The inverse is scaled by the inverse of one derived nonzero rational composition
coefficient. No rational square root or normalized theta operator is supplied. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterProjectiveRepresentationEquivalenceR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterThetaCoefficientReturnR14 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_equiv {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hsign : ∀ i ∈ Gamma C hgeo longest J rho,
      b.IsPos (C.act w i) ↔ b.IsPos i) :
    ∃ c : ℚ, c ≠ 0 ∧
      ∃ e : Representation.Equiv
        (Representation.coind (C.parabolic b J).subtype
          (standardInflated C (standardGeometry C hgeo) J hJ rho))
        (Representation.coind (C.parabolic b K).subtype
          (standardInflated C (standardGeometry C hgeo) K hK
            (transportedRho C J K (a : G)
              (inverse_levi_mem C hBN hroot J K w hw a ha) rho))),
        (∀ f, (e f).val = theta (K := ℂ) (C.radical b K) (a : G) f.val) ∧
        (∀ g, (e.symm g).val = rationalTheta (K := ℂ) (C.radical b J)
          (a : G)⁻¹ c⁻¹ g.val) := by
  let hn := inverse_levi_mem C hBN hroot J K w hw a ha
  let tau := transportedRho C J K (a : G) hn rho
  let CP := standardInducedSpace C (standardGeometry C hgeo) J hJ rho
  let CQ := standardInducedSpace C (standardGeometry C hgeo) K hK tau
  have hwi : C.imageSimple w⁻¹ K = J := by
    rw [← hw]
    exact CarterLongestConjugationR15.imageSimple_inv C w J
  have hai : QuotientGroup.mk' (D.B.subgroupOf D.N) a⁻¹ = w⁻¹ := by
    rw [map_inv, ha]
  have hi : ∀ l : C.levi J, (MulAut.conj ((a : G)⁻¹)⁻¹) (l : G) ∈ C.levi K := by
    simpa only [Subgroup.coe_inv] using
      inverse_levi_mem C hBN hroot K J w⁻¹ hwi a⁻¹ hai
  obtain ⟨c, hc, hcomp⟩ := CarterProjectiveCompositionR24.exists_theta_comp
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J K J hJ hK hJ w⁻¹ w hwi hw a⁻¹ a hai ha rho hirr hcusp (by
      intro beta hbeta hp _
      have hcancel : C.act w (C.act w⁻¹ beta) = beta :=
        CarterGalleryRootCertificatesR14.rootAction_inv_cancel P C.rootWeyl w beta
      have hGamma : C.act w⁻¹ beta ∈ Gamma C hgeo longest J rho := by
        apply (CarterOriginalWordNormalizationR15.Gamma_lift_iff
          C hBN hroot hgeo longest J K w hw a ha rho (C.act w⁻¹ beta)).mp
        rwa [hcancel]
      apply (hsign (C.act w⁻¹ beta) hGamma).mp
      rwa [hcancel])
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hraw (f : CP) :
      theta (K := ℂ) (C.radical b J) (a : G)⁻¹
          (theta (K := ℂ) (C.radical b K) (a : G) f.val) = (c : ℂ) • f.val := by
    simpa only [Subgroup.coe_inv, inv_mul_cancel,
      CarterAdditiveWordValueR15.theta_one C (standardGeometry C hgeo) J hJ rho f]
      using hcomp f
  let A : Module.End ℂ (G → Fin d → ℂ) := theta (K := ℂ) (C.radical b K) (a : G)
  let B : Module.End ℂ (G → Fin d → ℂ) :=
    rationalTheta (K := ℂ) (C.radical b J) (a : G)⁻¹ c⁻¹
  have hA (f : CP) : A f.val ∈ CQ :=
    full_theta_mem C (standardGeometry C hgeo) J K hJ hK (a : G) hn rho f
  have hB (g : CQ) : B g.val ∈ CP := by
    have hm := full_theta_mem C (standardGeometry C hgeo) K J hK hJ (a : G)⁻¹
      hi tau g
    dsimp only [tau] at hm
    rw [CarterTransportedRhoCompositionR15.transportedRho_inverse] at hm
    exact CP.smul_mem _ hm
  let FA : CP →ₗ[ℂ] CQ := LinearMap.codRestrict CQ (A.comp CP.subtype) hA
  let FB : CQ →ₗ[ℂ] CP := LinearMap.codRestrict CP (B.comp CQ.subtype) hB
  have hleft (f : CP) : FB (FA f) = f := by
    apply Subtype.ext
    change ((c⁻¹ : ℚ) : ℂ) • theta (K := ℂ) (C.radical b J) (a : G)⁻¹
      (theta (K := ℂ) (C.radical b K) (a : G) f.val) = f.val
    rw [hraw f]
    simp only [smul_smul, Rat.cast_inv, inv_mul_cancel₀ hcC, one_smul]
  have hright_values := CarterMovingReverseReflectionR15.scalar_reverse_equal_card
    (C.parabolic b J) (C.parabolic b K)
    (CarterParabolicCardinalityR15.parabolic_card_eq C hBN hroot hproduct
      (standardGeometry C hgeo) J K hJ hK w hw)
    (standardInflated C (standardGeometry C hgeo) J hJ rho)
    (standardInflated C (standardGeometry C hgeo) K hK tau)
    A B 1 one_ne_zero hA hB (by
      intro f
      have hv := congrArg Subtype.val (hleft f)
      change B (A f.val) = f.val at hv
      simpa only [one_smul] using hv)
  have hright (g : CQ) : FA (FB g) = g := by
    apply Subtype.ext
    change A (B g.val) = g.val
    simpa only [one_smul] using hright_values g
  let e : CP ≃ₗ[ℂ] CQ :=
    { toLinearMap := FA
      invFun := FB
      left_inv := hleft
      right_inv := hright }
  have he (f : CP) : (e f).val = A f.val := rfl
  have hinv (g : CQ) : (e.symm g).val = B g.val := rfl
  letI : Fintype (C.radical b K) := Fintype.ofFinite _
  let R := Representation.coind (C.parabolic b J).subtype
    (standardInflated C (standardGeometry C hgeo) J hJ rho)
  let T := Representation.coind (C.parabolic b K).subtype
    (standardInflated C (standardGeometry C hgeo) K hK tau)
  have hintertwines (g : G) : e.toLinearMap.comp (R g) = (T g).comp e.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (e (R g f)).val x = (e f).val (x * g)
    rw [he, he]
    change (Nat.card (C.radical b K) : ℂ)⁻¹ •
        ∑ u : C.radical b K, f.val (((a : G)⁻¹ * ((u : G)⁻¹ * x)) * g) =
      (Nat.card (C.radical b K) : ℂ)⁻¹ •
        ∑ u : C.radical b K, f.val ((a : G)⁻¹ * ((u : G)⁻¹ * (x * g)))
    simp only [mul_assoc]
  let q : Representation.Equiv R T := Representation.Equiv.mk e hintertwines
  exact ⟨c, hc, q, he, hinv⟩

end Feit.CarterProjectiveRepresentationEquivalenceR24

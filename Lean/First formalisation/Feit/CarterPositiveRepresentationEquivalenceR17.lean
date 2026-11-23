import Feit.CarterPositiveCarrierEquivalenceR17

/-! The actual positive theta carrier equivalence intertwines the original
right G-actions. Both value formulas and the literal inverse representative
are retained; no representation equivalence is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterPositiveRepresentationEquivalenceR17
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
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (hsign : ∀ i ∈ Gamma C hgeo longest J rho,
      b.IsPos (C.act w i) ↔ b.IsPos i) :
    ∃ e : Representation.Equiv
        (Representation.coind (C.parabolic b J).subtype
          (standardInflated C (standardGeometry C hgeo) J hJ rho))
        (Representation.coind (C.parabolic b K).subtype
          (standardInflated C (standardGeometry C hgeo) K hK
            (transportedRho C J K (a : G)
              (inverse_levi_mem C hBN hroot J K w hw a ha) rho))),
      (∀ f, (e f).val = rationalTheta (K := ℂ) (C.radical b K) (a : G)
        (z ^ C.coxeter.length w) f.val) ∧
      (∀ g, (e.symm g).val = rationalTheta (K := ℂ) (C.radical b J) (a : G)⁻¹
        (z ^ C.coxeter.length w⁻¹) g.val) := by
  letI : Fintype (C.radical b K) := Fintype.ofFinite _
  obtain ⟨e, he, hi⟩ := CarterPositiveCarrierEquivalenceR17.exists_equiv
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J K hJ hK w hw a ha rho hirr hcusp z hz hsign
  let R := Representation.coind (C.parabolic b J).subtype
    (standardInflated C (standardGeometry C hgeo) J hJ rho)
  let T := Representation.coind (C.parabolic b K).subtype
    (standardInflated C (standardGeometry C hgeo) K hK
      (transportedRho C J K (a : G)
        (inverse_levi_mem C hBN hroot J K w hw a ha) rho))
  have hintertwines (g : G) : e.toLinearMap.comp (R g) = (T g).comp e.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (e (R g f)).val x = (e f).val (x * g)
    rw [he, he]
    change ((z ^ C.coxeter.length w : ℚ) : ℂ) •
        ((Nat.card (C.radical b K) : ℂ)⁻¹ •
          ∑ u : C.radical b K, f.val (((a : G)⁻¹ * ((u : G)⁻¹ * x)) * g)) =
      ((z ^ C.coxeter.length w : ℚ) : ℂ) •
        ((Nat.card (C.radical b K) : ℂ)⁻¹ •
          ∑ u : C.radical b K, f.val ((a : G)⁻¹ * ((u : G)⁻¹ * (x * g))))
    simp only [mul_assoc]
  let q : Representation.Equiv R T := Representation.Equiv.mk e hintertwines
  exact ⟨q, he, hi⟩

end Feit.CarterPositiveRepresentationEquivalenceR17

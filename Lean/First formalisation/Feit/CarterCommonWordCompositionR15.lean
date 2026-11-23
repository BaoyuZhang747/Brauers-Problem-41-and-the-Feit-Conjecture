import Feit.CarterOriginalWordNormalizationR15
import Feit.CarterAdditiveWordValueR15

/-! Comparing the SAME constructed word on the original moving input with its
additive value gives a literal two-average composition. No word collapse or
operator composition is assumed. Representative replacement remains separate. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterCommonWordCompositionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterThetaCoefficientReturnR14
open CarterOffGammaRawReverseR15
open CarterThetaWordInductionR14 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)

theorem word_comp_value
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (L J : Finset I) (hL : L ⊆ b.support) (hJ : J ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C (standardLongest C longest) (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (htotal : C.coxeter.length (representativeWord n k) =
      ∑ i ∈ Finset.range k, C.coxeter.length (n i))
    (v : D.W) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C L rho)
    (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (hno : ∀ beta ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho),
      b.IsPos beta → ¬ b.IsPos (C.act (representativeWord n k) beta) →
        b.IsPos (C.act v⁻¹ beta)) :
    rationalTheta (K := ℂ) (C.radical b (S k))
        (representativeWord (fun j => (C.lift (n j) : G)) k)
        (z ^ C.coxeter.length (representativeWord n k))
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length v) f.val) =
      rationalTheta (K := ℂ) (C.radical b (S k))
        (representativeWord (fun j => (C.lift (n j) : G)) k * (m : G))
        (z ^ C.coxeter.length (representativeWord n k * v)) f.val := by
  let rhoJ := transportedRho C L J (m : G)
    (inverse_levi_mem C hBN hroot L J v hv m hm) rho
  let g : standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ :=
    ⟨rationalTheta (K := ℂ) (C.radical b J) (m : G)
        (z ^ C.coxeter.length v) f.val, by
      change (((z ^ C.coxeter.length v : ℚ) : ℂ) •
        theta (K := ℂ) (C.radical b J) (m : G) f.val) ∈
          standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ
      exact (standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ).smul_mem _
        (full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
          L J hL hJ v hv m hm rho f)⟩
  have hadd := CarterAdditiveWordValueR15.additive_word_value C hBN hroot
    (standardGeometry C hgeo) hG1 hG2 J hJ k n S hS0 hsub
    (fun j hj => (hstep ⟨j, hj⟩).2.2.2) htotal rhoJ g z
    (CarterOriginalIndexR15.square_root_ne_zero z hz)
  have hmove := CarterOriginalWordNormalizationR15.normalized_word_value
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    L J hL k n a S hS0 hsub hstep htotal v hv m hm rho hirr hcusp f z hz hno
  rw [hS0] at hmove
  exact hadd.symm.trans hmove

end Feit.CarterCommonWordCompositionR15

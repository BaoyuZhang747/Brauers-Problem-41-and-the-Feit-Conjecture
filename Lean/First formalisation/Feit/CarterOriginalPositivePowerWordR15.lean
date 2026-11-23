import Feit.CarterOriginalWordNormalizationR15
import Feit.CarterMovingPowerGammaR15

/-! A fixed actual gallery for a power of u composes at every literal power
prefix. The manuscript one-step positive-system hypothesis supplies the
previously internal no-negative-overlap condition. The word is independent
of the inducing vector; no normalized composition or period is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOriginalPositivePowerWordR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open CarterLiftWordBranchesR15 CarterFieldGammaPowersR15
open CarterRelativeActionR14 RadicalAverageTranslationR14
open CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem normalized_word_value {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (phi : FieldAction C pin) (hproduct : ReducedWordProduct C)
    (hcomm : OrderedCommutators C) (hG1 : FullToReducedGeometry C)
    (hG2 : AdditiveRootProduct C) (J : Finset I) (hJ : J ⊆ b.support)
    (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hchar : ∀ l : C.levi J,
      (phi.fieldRho J (movedRho C hBN hroot u J J hu rho)).character l = rho.character l)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (i j k : ℕ) (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ l ≤ k, S l ⊆ b.support)
    (hstep : ∀ l : Fin k, a l ∈ b.support ∧ a l ∉ S l ∧
      n l = standardWall C (standardLongest C longest) (S l) (a l) ∧
      S (l + 1) = C.imageSimple (n l) (S l))
    (hprod : representativeWord n k = u ^ i)
    (htotal : C.coxeter.length (representativeWord n k) =
      ∑ l ∈ Finset.range k, C.coxeter.length (n l))
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u ^ j)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    normalizedWord (K := ℂ) (fun l => C.radical b (S (l + 1)))
        (fun l => (C.lift (n l) : G)) (fun l => C.coxeter.length (n l)) z k
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length (u ^ j)) f.val) =
      rationalTheta (K := ℂ) (C.radical b J)
        (representativeWord (fun l => (C.lift (n l) : G)) k * (m : G))
        (z ^ C.coxeter.length (u ^ (i + j))) f.val := by
  have hSk : S k = J := by
    have h := CarterGalleryBranchesR15.imageSimple_prefix C J k n S hS0
      (fun l hl => (hstep ⟨l, hl⟩).2.2.2) k le_rfl
    rw [hprod, imageSimple_pow C J u hu i] at h
    exact h.symm
  have hvalue := CarterOriginalWordNormalizationR15.normalized_word_value C hBN hroot
    hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2 J J hJ k n a S
    hS0 hsub hstep htotal (u ^ j) (imageSimple_pow C J u hu j) m hm rho hirr hcusp
    f z hz (by
      intro beta hb hp hn
      have hGamma := CarterMovingPowerGammaR15.Gamma_lift_pow_eq C hBN hroot
        hgeo longest phi J u hu rho hchar j m hm
      rw [hGamma] at hb
      have hpos := CarterRelativePositiveSignsR15.ambient_positive C hgeo longest J hJ
        rho rho (u ^ i) (imageSimple_pow C J u hu i)
        (positiveRelativeGamma_pow C hBN hroot hgeo longest phi J u hu rho hchar
          hJ hpositive i) beta hb hp
      rw [hprod] at hn
      exact False.elim (hn hpos))
  simpa only [hS0, hSk, hprod, pow_add] using hvalue

end Feit.CarterOriginalPositivePowerWordR15

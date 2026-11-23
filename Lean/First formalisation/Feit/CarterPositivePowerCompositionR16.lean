import Feit.CarterOriginalPositivePowerWordR15
import Feit.CarterAdditiveWordValueR15
import Feit.CarterRepresentativeReplacementR16

/-! Actual normalized Carter averages at arbitrary lifts of powers compose.
One gallery is constructed from the original root data, evaluated in two
ways on the same vector, then replaced by the requested normalizer lift.
No word-collapse, representative multiplication or period is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterPositivePowerCompositionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterOffGammaRawReverseR15
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open CarterLiftWordBranchesR15 CarterFieldGammaPowersR15
open CarterRelativeActionR14 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem power_comp {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (i j : ℕ) (a m : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = u ^ i)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u ^ j)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    rationalTheta (K := ℂ) (C.radical b J) (a : G) (z ^ C.coxeter.length (u ^ i))
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length (u ^ j)) f.val) =
      rationalTheta (K := ℂ) (C.radical b J) ((a : G) * (m : G))
        (z ^ C.coxeter.length (u ^ (i + j))) f.val := by
  obtain ⟨k, n, alpha, S, hS0, hSk, hprod, hlen, hsub, hstep⟩ :=
    CarterGalleryWordR15.exists_word C (standardLongest C longest)
      J J hJ hJ (u ^ i) (imageSimple_pow C J u hu i)
  have htotal : C.coxeter.length (representativeWord n k) =
      ∑ l ∈ Finset.range k, C.coxeter.length (n l) := by
    rw [hprod]
    exact hlen
  let A : D.N := representativeWord (fun l => C.lift (n l)) k
  have hA : QuotientGroup.mk' (D.B.subgroupOf D.N) A = u ^ i := by
    change QuotientGroup.mk' (D.B.subgroupOf D.N)
      (representativeWord (fun l => C.lift (n l)) k) = u ^ i
    rw [lift_prefix_quotient, hprod]
  let rhoJ := transportedRho C J J (m : G)
    (inverse_levi_mem C hBN hroot J J (u ^ j) (imageSimple_pow C J u hu j) m hm) rho
  let g : standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ :=
    ⟨rationalTheta (K := ℂ) (C.radical b J) (m : G)
        (z ^ C.coxeter.length (u ^ j)) f.val, by
      change (((z ^ C.coxeter.length (u ^ j) : ℚ) : ℂ) •
        theta (K := ℂ) (C.radical b J) (m : G) f.val) ∈
          standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ
      exact (standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ).smul_mem _
        (full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
          J J hJ hJ (u ^ j) (imageSimple_pow C J u hu j) m hm rho f)⟩
  have hadd := CarterAdditiveWordValueR15.additive_word_value C hBN hroot
    (standardGeometry C hgeo) hG1 hG2 J hJ k n S hS0 hsub
    (fun l hl => (hstep ⟨l, hl⟩).2.2.2) htotal rhoJ g z
    (CarterOriginalIndexR15.square_root_ne_zero z hz)
  have hword := CarterOriginalPositivePowerWordR15.normalized_word_value C hBN hroot
    hgeo longest htwo hunramified hequal pin phi hproduct hcomm hG1 hG2 J hJ u hu
    rho hirr hcusp hchar hpositive i j k n alpha S hS0 hsub hstep hprod htotal m hm f z hz
  have hcomp : rationalTheta (K := ℂ) (C.radical b J) (A : G)
      (z ^ C.coxeter.length (u ^ i))
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length (u ^ j)) f.val) =
      rationalTheta (K := ℂ) (C.radical b J) ((A : G) * (m : G))
        (z ^ C.coxeter.length (u ^ (i + j))) f.val := by
    simpa only [A, g, hSk, hprod, lift_prefix_coe] using hadd.symm.trans hword
  exact (CarterRepresentativeReplacementR16.comp_iff_of_quotient_eq C hBN hroot
    (standardGeometry C hgeo) J J hJ hJ (u ^ j) (imageSimple_pow C J u hu j)
    m hm rho f A a (hA.trans ha.symm) (C.radical b J)
    (z ^ C.coxeter.length (u ^ i)) (z ^ C.coxeter.length (u ^ j))
    (z ^ C.coxeter.length (u ^ (i + j)))).mp hcomp

end Feit.CarterPositivePowerCompositionR16

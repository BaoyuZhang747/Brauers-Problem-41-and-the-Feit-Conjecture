import Feit.CarterCommonWordCompositionR15
import Feit.CarterRepresentativeReplacementR16

/-! Literal two-average composition under the actual root-sign condition.
The finite gallery and its lift product are constructed from the original
root data. The genuine torus defect then replaces that product by any lift.
The sign condition is internal geometry, to be discharged in the pair case. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterRootAdmissibleCompositionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open CarterLiftWordBranchesR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem theta_comp {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (L J K : Finset I) (hL : L ⊆ b.support) (hJ : J ⊆ b.support)
    (hK : K ⊆ b.support) (u v : D.W)
    (hu : C.imageSimple u J = K) (hv : C.imageSimple v L = J)
    (a m : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = u)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C L rho)
    (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (hno : ∀ beta ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho),
      b.IsPos beta → ¬ b.IsPos (C.act u beta) → b.IsPos (C.act v⁻¹ beta)) :
    rationalTheta (K := ℂ) (C.radical b K) (a : G) (z ^ C.coxeter.length u)
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length v) f.val) =
      rationalTheta (K := ℂ) (C.radical b K) ((a : G) * (m : G))
        (z ^ C.coxeter.length (u * v)) f.val := by
  obtain ⟨k, n, alpha, S, hS0, hSk, hprod, hlen, hsub, hstep⟩ :=
    CarterGalleryWordR15.exists_word C (standardLongest C longest) J K hJ hK u hu
  have htotal : C.coxeter.length (representativeWord n k) =
      ∑ l ∈ Finset.range k, C.coxeter.length (n l) := by
    rw [hprod]
    exact hlen
  let A : D.N := representativeWord (fun l => C.lift (n l)) k
  have hA : QuotientGroup.mk' (D.B.subgroupOf D.N) A = u := by
    change QuotientGroup.mk' (D.B.subgroupOf D.N)
      (representativeWord (fun l => C.lift (n l)) k) = u
    rw [lift_prefix_quotient, hprod]
  have hword := CarterCommonWordCompositionR15.word_comp_value C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2 L J hL hJ
    k n alpha S hS0 hsub hstep htotal v hv m hm rho hirr hcusp f z hz
    (by simpa only [hprod] using hno)
  have hcomp : rationalTheta (K := ℂ) (C.radical b K) (A : G)
      (z ^ C.coxeter.length u)
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length v) f.val) =
      rationalTheta (K := ℂ) (C.radical b K) ((A : G) * (m : G))
        (z ^ C.coxeter.length (u * v)) f.val := by
    simpa only [A, hSk, hprod, lift_prefix_coe] using hword
  exact (CarterRepresentativeReplacementR16.comp_iff_of_quotient_eq C hBN hroot
    (standardGeometry C hgeo) L J hL hJ v hv m hm rho f A a
    (hA.trans ha.symm) (C.radical b K) (z ^ C.coxeter.length u)
    (z ^ C.coxeter.length v) (z ^ C.coxeter.length (u * v))).mp hcomp

end Feit.CarterRootAdmissibleCompositionR16

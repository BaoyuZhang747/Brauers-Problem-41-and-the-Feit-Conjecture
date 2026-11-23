import Feit.CarterOriginalProjectiveWordR24
import Feit.CarterRootAdmissibleCompositionR16

/-! Square-free composition on the original induced carrier. A single
nonzero rational coefficient is derived before all inputs, first on the same
gallery and then after its actual torus-defect representative replacement. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterProjectiveCompositionR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterThetaCoefficientReturnR14
open CarterOffGammaRawReverseR15
open CarterThetaWordInductionR14 RadicalAverageTranslationR14
open CarterLiftWordBranchesR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)

theorem exists_word_comp_value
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
    (hno : ∀ beta ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho),
      b.IsPos beta → ¬ b.IsPos (C.act (representativeWord n k) beta) →
        b.IsPos (C.act v⁻¹ beta)) :
    ∃ c : ℚ, c ≠ 0 ∧
      ∀ f : standardInducedSpace C (standardGeometry C hgeo) L hL rho,
        theta (K := ℂ) (C.radical b (S k))
            (representativeWord (fun j => (C.lift (n j) : G)) k)
            (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
          (c : ℂ) • theta (K := ℂ) (C.radical b (S k))
            (representativeWord (fun j => (C.lift (n j) : G)) k * (m : G)) f.val := by
  obtain ⟨c, hc, hvalue⟩ := CarterOriginalProjectiveWordR24.exists_projective_word_value
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    L J hL k n a S hS0 hsub hstep htotal v hv m hm rho hirr hcusp hno
  refine ⟨c, hc, ?_⟩
  intro f
  let rhoJ := transportedRho C L J (m : G)
    (inverse_levi_mem C hBN hroot L J v hv m hm) rho
  let g : standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ :=
    ⟨theta (K := ℂ) (C.radical b J) (m : G) f.val,
      full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
        L J hL hJ v hv m hm rho f⟩
  have hadd := CarterAdditiveWordValueR15.additive_word_value C hBN hroot
    (standardGeometry C hgeo) hG1 hG2 J hJ k n S hS0 hsub
    (fun j hj => (hstep ⟨j, hj⟩).2.2.2) htotal rhoJ g 1 one_ne_zero
  have hmove := hvalue f
  rw [hS0] at hmove
  simpa only [rationalTheta, one_pow, Rat.cast_one, one_smul] using hadd.symm.trans hmove

theorem exists_theta_comp {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hno : ∀ beta ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho),
      b.IsPos beta → ¬ b.IsPos (C.act u beta) → b.IsPos (C.act v⁻¹ beta)) :
    ∃ c : ℚ, c ≠ 0 ∧
      ∀ f : standardInducedSpace C (standardGeometry C hgeo) L hL rho,
        theta (K := ℂ) (C.radical b K) (a : G)
            (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
          (c : ℂ) • theta (K := ℂ) (C.radical b K) ((a : G) * (m : G)) f.val := by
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
  obtain ⟨c, hc, hword⟩ := exists_word_comp_value C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2 L J hL hJ
    k n alpha S hS0 hsub hstep htotal v hv m hm rho hirr hcusp
    (by simpa only [hprod] using hno)
  refine ⟨c, hc, ?_⟩
  intro f
  have hcomp : rationalTheta (K := ℂ) (C.radical b K) (A : G) 1
      (rationalTheta (K := ℂ) (C.radical b J) (m : G) 1 f.val) =
      rationalTheta (K := ℂ) (C.radical b K) ((A : G) * (m : G)) c f.val := by
    simpa only [rationalTheta, LinearMap.smul_apply, Rat.cast_one, one_smul, A, hSk, lift_prefix_coe]
      using hword f
  have h := (CarterRepresentativeReplacementR16.comp_iff_of_quotient_eq C hBN hroot
    (standardGeometry C hgeo) L J hL hJ v hv m hm rho f A a
    (hA.trans ha.symm) (C.radical b K) 1 1 c).mp hcomp
  simpa only [rationalTheta, LinearMap.smul_apply, Rat.cast_one, one_smul] using h

end Feit.CarterProjectiveCompositionR24

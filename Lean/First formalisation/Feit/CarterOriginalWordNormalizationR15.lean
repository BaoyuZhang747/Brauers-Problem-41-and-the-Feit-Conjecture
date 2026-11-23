import Feit.CarterLiftWordNormalizationR15
import Feit.CarterMovingLiftReverseValueR15
import Feit.CarterLiftGammaComparisonR15
import Feit.CarterGammaMovingR15
import Feit.CarterTransportedCuspidalR15

/-! The actual moving source conditions discharge the decreasing raw branch
in the finite normalization proof. Gamma, irreducibility and cuspidality are
transported from the same original representation through each literal lift.
The finite word is the certificate constructed by exists_word; no operator
composition, current-source condition or Gamma covariance is an input. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOriginalWordNormalizationR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterOffGammaRawReverseR15
open CarterLiftGammaComparisonR15 CarterGammaMovingR15
open CarterTransportedIrreducibleR15 CarterTransportedCuspidalR15
open CarterGalleryBranchesR15 CarterLiftWordBranchesR15
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open RadicalAverageTranslationR14 CarterAdditiveGalleryR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)

theorem Gamma_lift_iff (L J : Finset I) (v : D.W)
    (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ)) (i : I) :
    C.act v i ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho) ↔
      i ∈ Gamma C hgeo longest L rho := by
  rw [Gamma_transported_eq_moved C hBN hroot hgeo longest L J v hv m hm rho]
  subst J
  exact Gamma_moving_iff C hBN hroot hgeo longest v L rho i

theorem normalized_word_value
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (L J : Finset I) (hL : L ⊆ b.support) (k : ℕ)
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
    normalizedWord (K := ℂ) (fun j => C.radical b (S (j + 1)))
        (fun j => (C.lift (n j) : G)) (fun j => C.coxeter.length (n j)) z k
        (rationalTheta (K := ℂ) (C.radical b (S 0)) (m : G)
          (z ^ C.coxeter.length v) f.val) =
      rationalTheta (K := ℂ) (C.radical b (S k))
        (representativeWord (fun j => (C.lift (n j) : G)) k * (m : G))
        (z ^ C.coxeter.length (representativeWord n k * v)) f.val := by
  let vj (j : ℕ) := representativeWord n j * v
  let mj (j : ℕ) := representativeWord (fun i => C.lift (n i)) j * m
  have himage (j : Fin k) : C.imageSimple (vj j) L = S j := by
    change C.imageSimple (representativeWord n j * v) L = S j
    rw [imageSimple_mul, hv]
    exact imageSimple_prefix C J k n S hS0
      (fun i hi => (hstep ⟨i, hi⟩).2.2.2) j (Nat.le_of_lt j.isLt)
  have hquot (j : Fin k) : QuotientGroup.mk' (D.B.subgroupOf D.N) (mj j) = vj j := by
    change QuotientGroup.mk' (D.B.subgroupOf D.N)
      (representativeWord (fun i => C.lift (n i)) j * m) = representativeWord n j * v
    rw [map_mul, lift_prefix_quotient, hm]
  let rhoj (j : Fin k) := transportedRho C L (S j) (mj j : G)
    (inverse_levi_mem C hBN hroot L (S j) (vj j) (himage j) (mj j) (hquot j)) rho
  let GammaV := Gamma C hgeo longest J (transportedRho C L J (m : G)
    (inverse_levi_mem C hBN hroot L J v hv m hm) rho)
  let GammaCurrent (j : Fin k) := Gamma C hgeo longest (S j) (rhoj j)
  have hcov : ∀ i, C.act v i ∈ GammaV ↔ i ∈ Gamma C hgeo longest L rho :=
    Gamma_lift_iff C hBN hroot hgeo longest L J v hv m hm rho
  have hcurrent : ∀ (j : Fin k) i,
      C.act (representativeWord n j * v) i ∈ GammaCurrent j ↔
        i ∈ Gamma C hgeo longest L rho := by
    intro j i
    exact Gamma_lift_iff C hBN hroot hgeo longest L (S j) (vj j)
      (himage j) (mj j) (hquot j) rho i
  apply CarterLiftWordNormalizationR15.normalized_word_value C hBN hroot
    (standardGeometry C hgeo) hG1 hG2 (standardLongest C longest)
    L J hL k n a S hS0 hsub hstep v hv m hm rho f z (Fintype.card F : ℚ)
    (CarterOriginalIndexR15.square_root_ne_zero z hz) hz.symm
  intro j hdec
  have hoff : a j ∉ GammaCurrent j := by
    rcases wall_branch C (standardLongest C longest) L J hL k n a S
      hS0 hsub hstep htotal v hv (Gamma C hgeo longest L rho) GammaV
      GammaCurrent hcov hcurrent hno j with ⟨_, hinc⟩ | ⟨_, _, _, hoff⟩
    · have htne : n j ≠ 1 := by
        intro he
        have hneg := CarterRelativeWallSignR15.standardWall_negative C
          (standardLongest C longest) (S j) (hsub j (Nat.le_of_lt j.isLt))
          (a j) (hstep j).1 (hstep j).2.1
        rw [← (hstep j).2.2.1, he] at hneg
        exact hneg (by simpa [RootCoordinates.act] using b.isPos_of_mem_support (hstep j).1)
      have htpos : 0 < C.coxeter.length (n j) := Nat.pos_of_ne_zero
        (fun hzero => htne (C.coxeter.length_eq_zero_iff.mp hzero))
      omega
    · exact hoff
  have hjirr : Representation.IsIrreducible (rhoj j) :=
    (transportedRho_isIrreducible_iff C hBN hroot L (S j) (vj j)
      (himage j) (mj j) (hquot j) rho).mpr hirr
  have hjcusp : Cuspidal C (S j) (rhoj j) :=
    transportedRho_cuspidal C hBN hroot hproduct hcomm (standardGeometry C hgeo)
      L (S j) hL (hsub j (Nat.le_of_lt j.isLt)) (vj j)
      (himage j) (mj j) (hquot j) rho hcusp
  have hn : wall C longest b (S j) (a j) = n j := (hstep j).2.2.1.symm
  have hwall : C.imageSimple (wall C longest b (S j) (a j)) (S j) = S (j + 1) := by
    rw [hn]
    exact (hstep j).2.2.2.symm
  have hh := CarterMovingLiftReverseValueR15.moving_reverse_value C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct L (S j) (S (j + 1)) hL
    (hsub j (Nat.le_of_lt j.isLt)) (hsub (j + 1) j.isLt)
    (a j) (hstep j).1 (hstep j).2.1 hwall (vj j) (himage j) (mj j) (hquot j)
    rho f ⟨hjirr, hjcusp, hoff⟩
  simpa only [hn, mj, RootCoordinates.representative] using hh

theorem exists_normalized_word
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
    (hu : C.imageSimple u J = K) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C L rho)
    (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (hno : ∀ beta ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho),
      b.IsPos beta → ¬ b.IsPos (C.act u beta) → b.IsPos (C.act v⁻¹ beta)) :
    ∃ (k : ℕ) (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I),
      S 0 = J ∧ S k = K ∧ representativeWord n k = u ∧
      C.coxeter.length u = ∑ j ∈ Finset.range k, C.coxeter.length (n j) ∧
      (∀ j ≤ k, S j ⊆ b.support) ∧
      (∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
        n j = standardWall C (standardLongest C longest) (S j) (a j) ∧
        S (j + 1) = C.imageSimple (n j) (S j)) ∧
      normalizedWord (K := ℂ) (fun j => C.radical b (S (j + 1)))
          (fun j => (C.lift (n j) : G)) (fun j => C.coxeter.length (n j)) z k
          (rationalTheta (K := ℂ) (C.radical b J) (m : G)
            (z ^ C.coxeter.length v) f.val) =
        rationalTheta (K := ℂ) (C.radical b K)
          (representativeWord (fun j => (C.lift (n j) : G)) k * (m : G))
          (z ^ C.coxeter.length (u * v)) f.val := by
  obtain ⟨k, n, a, S, hS0, hSk, hprod, hlen, hsub, hstep⟩ :=
    CarterGalleryWordR15.exists_word C (standardLongest C longest) J K hJ hK u hu
  have htotal : C.coxeter.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, C.coxeter.length (n j) := by
    rw [hprod]
    exact hlen
  have hvalue := normalized_word_value C hBN hroot hgeo longest htwo hunramified
    hequal pin hproduct hcomm hG1 hG2 L J hL k n a S hS0 hsub hstep htotal
    v hv m hm rho hirr hcusp f z hz (by simpa only [hprod] using hno)
  refine ⟨k, n, a, S, hS0, hSk, hprod, hlen, hsub, hstep, ?_⟩
  simpa only [hS0, hSk, hprod] using hvalue

end Feit.CarterOriginalWordNormalizationR15

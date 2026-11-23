import Feit.CarterGalleryCoefficientR24
import Feit.CarterOriginalProjectiveWordR24

/-! The same original gallery has the exact coefficient q^(-D), where D
is its weighted decrease sum. Its length defect follows from the actual wall
branches. No square root, representative change or Hecke parameter is supplied. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOriginalGalleryCoefficientR24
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

def galleryDecrease (n : ℕ → D.W) (v : D.W) (k : ℕ) : ℕ :=
  CarterGalleryCoefficientR24.decreaseSum (fun j => C.coxeter.length (n j))
    (fun j => C.coxeter.length (representativeWord n j * v)) k

theorem gallery_length_defect
    (L J : Finset I) (hL : L ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C (standardLongest C longest) (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (htotal : C.coxeter.length (representativeWord n k) =
      ∑ i ∈ Finset.range k, C.coxeter.length (n i))
    (v : D.W) (hv : C.imageSimple v L = J) :
    2 * galleryDecrease C n v k + C.coxeter.length (representativeWord n k * v) =
      C.coxeter.length (representativeWord n k) + C.coxeter.length v := by
  have hh := CarterGalleryCoefficientR24.length_defect
    (fun j => C.coxeter.length (n j))
    (fun j => C.coxeter.length (representativeWord n j * v)) k (by
      intro j hj
      rcases length_branch C (standardLongest C longest) L J hL k n a S
        hS0 hsub hstep v hv ⟨j, hj⟩ with ⟨_, hinc⟩ | ⟨_, hdec⟩
      · exact Or.inl (by simpa only [representativeWord, mul_assoc] using hinc)
      · exact Or.inr (by simpa only [representativeWord, mul_assoc] using hdec))
  simpa only [galleryDecrease, representativeWord, one_mul, ← htotal] using hh

theorem raw_word_value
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
    (hno : ∀ beta ∈ Gamma C hgeo longest J
        (transportedRho C L J (m : G)
          (inverse_levi_mem C hBN hroot L J v hv m hm) rho),
      b.IsPos beta → ¬ b.IsPos (C.act (representativeWord n k) beta) →
        b.IsPos (C.act v⁻¹ beta)) :
    ∀ f : standardInducedSpace C (standardGeometry C hgeo) L hL rho,
      normalizedWord (K := ℂ) (fun j => C.radical b (S (j + 1)))
          (fun j => (C.lift (n j) : G)) (fun j => C.coxeter.length (n j)) 1 k
          (theta (K := ℂ) (C.radical b (S 0)) (m : G) f.val) =
        ((((Fintype.card F : ℚ) ^ galleryDecrease C n v k)⁻¹ : ℚ) : ℂ) •
          theta (K := ℂ) (C.radical b (S k))
            (representativeWord (fun j => (C.lift (n j) : G)) k * (m : G)) f.val := by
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
    CarterOriginalWordNormalizationR15.Gamma_lift_iff C hBN hroot hgeo longest L J v hv m hm rho
  have hcurrent : ∀ (j : Fin k) i,
      C.act (representativeWord n j * v) i ∈ GammaCurrent j ↔
        i ∈ Gamma C hgeo longest L rho := by
    intro j i
    exact CarterOriginalWordNormalizationR15.Gamma_lift_iff C hBN hroot hgeo longest L (S j) (vj j)
      (himage j) (mj j) (hquot j) rho i
  have hreverse (j : Fin k)
      (hdec : C.coxeter.length (representativeWord n j * v) =
        C.coxeter.length (n j) + C.coxeter.length (n j * (representativeWord n j * v)))
      (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho) :
      theta (K := ℂ) (C.radical b (S (j + 1))) (C.lift (n j) : G)
          (theta (K := ℂ) (C.radical b (S j)) (C.lift (n j) : G)⁻¹
            (theta (K := ℂ) (C.radical b (S (j + 1)))
              ((C.lift (n j) * (representativeWord (fun i => C.lift (n i)) j * m) : D.N) : G)
              f.val)) =
        ((((Fintype.card F : ℚ) ^ C.coxeter.length (n j) : ℚ) : ℂ))⁻¹ •
          theta (K := ℂ) (C.radical b (S (j + 1)))
            ((C.lift (n j) * (representativeWord (fun i => C.lift (n i)) j * m) : D.N) : G)
            f.val := by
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
  have hh := CarterGalleryCoefficientR24.raw_word_value (K := ℂ)
    (fun j => C.radical b (S (j + 1))) (fun j => (C.lift (n j) : G))
    (fun j => C.coxeter.length (n j))
    (fun j => C.coxeter.length (representativeWord n j * v))
    (fun j (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho) =>
      theta (K := ℂ) (C.radical b (S j))
        (representativeWord (fun i => (C.lift (n i) : G)) j * (m : G)) f.val) (Fintype.card F) k (by
    intro j hj
    let jj : Fin k := ⟨j, hj⟩
    have htne : n j ≠ 1 := by
      intro he
      have hneg := CarterRelativeWallSignR15.standardWall_negative C
        (standardLongest C longest) (S j) (hsub j (Nat.le_of_lt hj))
        (a jj) (hstep jj).1 (hstep jj).2.1
      rw [← (hstep jj).2.2.1, he] at hneg
      exact hneg (by simpa [RootCoordinates.act] using b.isPos_of_mem_support (hstep jj).1)
    have htpos : 0 < C.coxeter.length (n j) := Nat.pos_of_ne_zero
      (fun hzero => htne (C.coxeter.length_eq_zero_iff.mp hzero))
    rcases length_branch C (standardLongest C longest) L J hL k n a S
      hS0 hsub hstep v hv jj with ⟨_, hinc⟩ | ⟨_, hdec⟩
    · refine Or.inl ⟨?_, ?_⟩
      · simpa only [jj, representativeWord, mul_assoc] using hinc
      intro f
      rcases raw_branch C hBN hroot (standardGeometry C hgeo) hG1 hG2
        (standardLongest C longest) L J hL k n a S hS0 hsub hstep
        v hv m hm rho f jj with ⟨hlen, hraw⟩ | ⟨hlen, _⟩
      · simpa only [jj, representativeWord, Rat.cast_one, one_smul, Subgroup.coe_mul,
          lift_prefix_coe, mul_assoc] using hraw
      · dsimp only [jj] at hinc hlen
        omega
    · refine Or.inr ⟨?_, ?_⟩
      · simpa only [jj, representativeWord, mul_assoc] using hdec
      intro f
      rcases raw_branch C hBN hroot (standardGeometry C hgeo) hG1 hG2
        (standardLongest C longest) L J hL k n a S hS0 hsub hstep
        v hv m hm rho f jj with ⟨hlen, _⟩ | ⟨_, hfactor⟩
      · dsimp only [jj] at hdec hlen
        omega
      · have hv := (congrArg
          (fun y => theta (K := ℂ) (C.radical b (S (j + 1))) (C.lift (n j) : G) y)
          hfactor).trans (hreverse jj hdec f)
        simpa only [jj, representativeWord, Rat.cast_inv, Subgroup.coe_mul,
          lift_prefix_coe, mul_assoc] using hv)
  intro f
  simpa only [galleryDecrease, representativeWord, one_mul] using hh f

end Feit.CarterOriginalGalleryCoefficientR24

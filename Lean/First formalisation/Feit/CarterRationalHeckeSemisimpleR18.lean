import Feit.CarterRationalHeckeBasisR18
import Feit.CarterGammaCoxeterWordsR18
import Feit.CarterNormalizedOperatorBraidR18
import Feit.PositiveCoxeterRegularR2

/-! The literal rational Hecke quotient of the actual normalized Gamma
operators is semisimple. Its Coxeter basis is constructed, and the scalar
parameter braids follow from the actual odd-order parameter equality.
Rational splitting is a separate conclusion. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRationalHeckeSemisimpleR18
open Representation CoinducedSupportEvaluationR16 CarterCoefficientSupportSpaceR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open PositiveExtremeRayR17 ParabolicLeviProjectionR13 CarterGammaWordMinimumR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open FinitePositiveConeGeneratorsR17 CoxeterHeckePresentationR2

private theorem scalar_alternating_even {ι A : Type*} [Monoid A]
    (q : ι → A) (i j : ι) (k : ℕ) :
    word q (CoxeterSystem.alternatingWord i j (2 * k)) = (q i * q j) ^ k := by
  induction k with
  | zero => simp [word, CoxeterSystem.alternatingWord]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simp only [word, List.map_concat, List.prod_concat]
    change (word q (CoxeterSystem.alternatingWord i j (2 * k)) * q i) * q j =
      (q i * q j) ^ (k + 1)
    rw [ih, pow_succ, mul_assoc]

private theorem scalar_alternating_eq {ι A : Type*} [Monoid A]
    (q : ι → A) (i j : ι) (h : q i = q j) (n : ℕ) :
    word q (CoxeterSystem.alternatingWord i j n) =
      word q (CoxeterSystem.alternatingWord j i n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simp only [word, List.map_concat, List.prod_concat]
    change word q (CoxeterSystem.alternatingWord j i n) * q j =
      word q (CoxeterSystem.alternatingWord i j n) * q i
    rw [ih, h]

theorem scalar_braid_of_odd {ι A : Type*} [CommMonoid A]
    (M : CoxeterMatrix ι) (q : ι → A)
    (hodd : ∀ i j, ¬Even (M i j) → q i = q j) (i j : ι) :
    word q (CoxeterSystem.braidWord M i j) =
      word q (CoxeterSystem.braidWord M j i) := by
  unfold CoxeterSystem.braidWord
  rw [M.symmetric j i]
  by_cases h : Even (M i j)
  · obtain ⟨k, hk⟩ := h
    have hm : M i j = 2 * k := by omega
    rw [hm, scalar_alternating_even, scalar_alternating_even, mul_comm (q i) (q j)]
  · exact scalar_alternating_eq q i j (hodd i j h) (M i j)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem isSemisimple {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
    (hcusp : Cuspidal C J rho) (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    let s := simple C hBN hroot hgeo longest J rho T hT
    let M := CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
    ∀ A : T → CoinducedSupportBasisR17.End (C.parabolic b J) Z,
      (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
      (∀ i, A i ≠ 0) → ∀ param : T → ℚ,
      (∀ i, 1 < param i) →
      (∀ i, (A i).toLinearMap * (A i).toLinearMap =
        ((param i : ℂ) - 1) • (A i).toLinearMap + (param i : ℂ) • 1) →
      (∀ i, LinearIndependent ℂ ![(A i).toLinearMap, 1]) →
      IsSemisimpleRing (CoxeterHeckePresentationR2.Algebra ℚ M param) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s M A hA hnA param hparam hquad hind
  obtain ⟨B, hB⟩ := CarterRationalHeckeBasisR18.exists_reduced_basis
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen hlin
    A hA hnA param hparam hquad hind
  let cs := CarterGammaCoxeterSystemR18.system
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  have hred : ∀ l, cs.IsReduced l →
      B (cs.wordProd l) = word (generator ℚ M param) l := by
    intro l hl
    rw [CarterGammaCoxeterWordsR18.system_wordProd
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen]
    exact hB l ((CarterGammaCoxeterWordsR18.system_isReduced_iff
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen l).mp hl)
  have hodd : ∀ i j, ¬Even (M i j) → param i = param j := by
    intro i j hij
    exact (CarterNormalizedOperatorBraidR18.alternating_eq
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
      hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen
      A hA hnA param hparam hquad hind i j).2 hij
  exact PositiveCoxeterRegularR2.isSemisimple cs param B hred
    (scalar_braid_of_odd M param hodd) (fun i => lt_trans zero_lt_one (hparam i))

end Feit.CarterRationalHeckeSemisimpleR18

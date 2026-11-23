import Feit.CarterProjectiveSimpleBasisR24
import Feit.CarterSupportBasisComparisonR17
import Feit.CarterGammaReducedSignsR17
import Feit.HeckeProjectiveBraidR17

/-! Literal reduced words in the constructed relative simple reflections give
nonzero scalar multiples of one fixed original support basis. Every scalar,
including the empty-word scalar, is derived. The supplied simple operators
are the actual nonzero supported family; no word-product or braid is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveReducedWordsR24
open Representation CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open CoinducedSupportBasisR17 CarterCoefficientSupportSpaceR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 ParabolicLeviProjectionR13
open CarterGammaWordMinimumR17 CarterGammaWordActionR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open FinitePositiveConeGeneratorsR17 CarterSupportBasisComparisonR17
open CoxeterHeckePresentationR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_basis_reduced_words {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hcusp : Cuspidal C J rho)
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    let s := simple C hBN hroot hgeo longest J rho T hT
    let hs := simple_square C hBN hroot hgeo longest J rho T hT
    ∃ B : Module.Basis {w : D.W // pairStabilizes C J rho w} ℂ (End (C.parabolic b J) Z),
      (∀ (w : {w : D.W // pairStabilizes C J rho w}) x y,
        cellOf (C.parabolic b J) x ≠ cellOf (C.parabolic b J) (C.representative w) →
          kernel (C.parabolic b J) Z (B w) x y = 0) ∧
      ∀ A : T → End (C.parabolic b J) Z,
        (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
        (∀ i, A i ≠ 0) → ∀ l : List T, IsReduced s hs l →
          ∃ hp : pairStabilizes C J rho (wordProd s l), ∃ c : ℂˣ,
            word (fun i => (A i).toLinearMap) l =
              (c : ℂ) • (B ⟨wordProd s l, hp⟩).toLinearMap := by
  let geo := standardGeometry C hgeo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
  let s := simple C hBN hroot hgeo longest J rho T hT
  let hs := simple_square C hBN hroot hgeo longest J rho T hT
  obtain ⟨B, hB, hstep⟩ :=
    CarterProjectiveSimpleBasisR24.exists_support_basis_simple_product
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
      hstruct hG1Sig hG2Sig J hJ rho hcusp
  have hBm (w : {w : D.W // pairStabilizes C J rho w}) :
      B w ∈ supportSpace (C.parabolic b J) Z (C.representative w) := by
    intro v x hx
    exact hB w x v (fun he => hx ((cell_eq_iff _ _ _).mp he))
  have hp1 := pair_one C J rho
  letI : Nontrivial rho.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  have hrep1 : C.representative 1 = (1 : G) := congrArg Subtype.val C.lift_one
  have hIm : (1 : End (C.parabolic b J) Z) ∈
      supportSpace (C.parabolic b J) Z (C.representative 1) := by
    rw [hrep1]
    exact identity_mem_support _ _
  obtain ⟨c1, hc1⟩ := compare_supported C hBN hproduct hroot geo pin J hJ rho 1 hp1
    1 (B ⟨1, hp1⟩) hIm (hBm ⟨1, hp1⟩) (identity_ne_zero _ _) (B.ne_zero _)
  refine ⟨B, hB, ?_⟩
  intro A hA hnA l
  induction l with
  | nil =>
    intro hred
    refine ⟨hp1, c1, ?_⟩
    exact congrArg IntertwiningMap.toLinearMap hc1
  | cons i l ih =>
    intro hred
    have ht : IsReduced s hs l :=
      (reduced_append_parts s hs [i] l (by simpa using hred)).2.1
    obtain ⟨hp, c, hc⟩ := ih ht
    let v : {w : D.W // pairStabilizes C J rho w} := ⟨wordProd s l, hp⟩
    have hact : actionHom C hBN hroot hgeo longest J rho T hT (wordElement s l) =
        relativeEquiv C J (wordProd s l) hp.1 := rfl
    have hpos := CarterGammaReducedSignsR17.positive_inverse_tail_of_reduced
      C hBN hroot hgeo longest J hJ rho T hT hext hgen i l hred
    rw [map_inv, hact] at hpos
    change (relativeEquiv C J (v : D.W) v.property.1).symm i ∈
      positiveRelativeGamma C hgeo longest J rho at hpos
    obtain ⟨hp', r, hr⟩ := hstep i (hT i i.property) (hext i i.property) v hpos
    let si : {w : D.W // pairStabilizes C J rho w} :=
      ⟨s i, chosen_pair C hBN hroot hgeo longest J rho i (hT i i.property)⟩
    obtain ⟨a, ha⟩ := compare_supported C hBN hproduct hroot geo pin J hJ rho
      (s i) si.property (A i) (B si) (hA i) (hBm si) (hnA i) (B.ne_zero si)
    have ha' : (A i).toLinearMap = (a : ℂ) • (B si).toLinearMap :=
      congrArg IntertwiningMap.toLinearMap ha
    have hr' : (B si).toLinearMap * (B v).toLinearMap =
        (r : ℂ) • (B ⟨s i * (v : D.W), hp'⟩).toLinearMap :=
      congrArg IntertwiningMap.toLinearMap hr
    refine ⟨hp', a * c * r, ?_⟩
    rw [word_cons, ha', hc, smul_mul_assoc, mul_smul_comm, hr']
    simp only [smul_smul, Units.val_mul, mul_assoc]
    rfl

end Feit.CarterProjectiveReducedWordsR24

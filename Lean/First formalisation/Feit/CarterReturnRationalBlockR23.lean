import Feit.CarterReturnRationalSquareR23
import Feit.RationalMatrixBlockScalarExtensionR23

/-! The whole retained Phi/Psi square carries every rational matrix block
at the SAME index through the original comparison. Both algebra actions
are the existing stored actions; no decomposition or range is reselected. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterReturnRationalBlockR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 CarterReturnRationalRealizationR22
open CarterReturnRationalSquareR23 StandardMatrixProductCornerR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg)
  (CarterConstructedLongestFactsR15.allBaseChoices C) J rho (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

local notation "K" => FiniteCyclotomicRealisation.field
  (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "cmp" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
local notation "alphaK" => HeckeRationalActionRecognitionR18.rationalEquiv
  (K) (mat) data.core.param (RK) data.realizations.Psi
local notation "alphaC" => rationalRealization C hstruct hroot hlevi F J hJ u hu
  rho hirr Xi hext hB r horder hweyl W data

local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
    MatrixProduct («K» := ℚ) n) (i : ι) (b0 : Matrix (n i) (n i) ℚ)

theorem rationalBlock_comparison :
    cmp (1 ⊗ₜ[K] MatrixComponentRangeR14.component n (RK)
      (RationalHeckeCornerR2.matrixDecomposition n eA (RK) (alphaK)) i
      (b0.map (algebraMap ℚ K))) =
    MatrixComponentRangeR14.component n (R)
      (RationalHeckeCornerR2.matrixDecomposition n eA (R) (alphaC)) i
      (b0.map (algebraMap ℚ ℂ)) := by
  exact RationalMatrixBlockScalarExtensionR23.rational_block_comparison K n ℂ
    eA (alphaK) (alphaC) (cmp)
    (rationalRealization_square C hstruct hroot hlevi F J hJ u hu
      rho hirr Xi hext hB r horder hweyl W data) i b0

theorem rationalBlock_map :
    (E).conjRingEquiv
      ((MatrixComponentRangeR14.component n (RK)
        (RationalHeckeCornerR2.matrixDecomposition n eA (RK) (alphaK)) i
        (b0.map (algebraMap ℚ K))).toLinearMap.baseChange ℂ) =
      (MatrixComponentRangeR14.component n (R)
        (RationalHeckeCornerR2.matrixDecomposition n eA (R) (alphaC)) i
        (b0.map (algebraMap ℚ ℂ))).toLinearMap := by
  have hc := CarterFiniteModelCommutantR18.comparison_one_tmul_toLinearMap
    C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
    (MatrixComponentRangeR14.component n (RK)
      (RationalHeckeCornerR2.matrixDecomposition n eA (RK) (alphaK)) i
      (b0.map (algebraMap ℚ K)))
  exact hc.symm.trans (congrArg
    (fun T : Representation.IntertwiningMap (R) (R) => T.toLinearMap)
    (rationalBlock_comparison C hstruct hroot hlevi F J hJ u hu
      rho hirr Xi hext hB r horder hweyl W data n eA i b0))

end Feit.CarterReturnRationalBlockR23

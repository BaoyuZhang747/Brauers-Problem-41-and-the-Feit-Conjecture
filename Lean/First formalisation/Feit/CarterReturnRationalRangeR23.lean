import Feit.CarterReturnRationalSquareR23
import Feit.CarterFiniteModelRangeBaseChangeR19

/-! The same retained Phi/Psi square identifies the primitive ranges of the
same rational idempotent. The coefficient comparison and both matrix indices
are fixed throughout; no decomposition, constituent or realization is chosen. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterReturnRationalRangeR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 CarterReturnRationalRealizationR22
open CyclicLiftFiniteCyclotomicModelR16 StandardMatrixProductCornerR2
open RepresentationIdempotentCornerR2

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
local notation "eLower" => Representation.Equiv.symm
  (lowerComparison F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup («R» := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

/-- The two literal images of one rational idempotent agree under comparison. -/
theorem rationalImage_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i) :
    cmp (1 ⊗ₜ[K] RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j) =
      RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j := by
  exact CarterReturnRationalSquareR23.rationalRealization_square
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W data
    (RationalMatrixBaseChangeR2.rationalIdempotent n eA i j)

/-- The fixed coefficient comparison restricts to the same selected rational
range and the complex range from the retained original Phi. -/
theorem exists_rationalRangeEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i) :
    letI : AddCommGroup
        (Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j)) :=
      Submodule.addCommGroup («R» := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
    ∃ e : Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (RationalHeckeCornerR2.rationalRangeRepresentation n eA (RK) (alphaK) i j))
      (RationalHeckeCornerR2.rationalRangeRepresentation n eA (R) (alphaC) i j),
      ∀ (a : ℂ)
        (x : Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j)),
        rangeEmbedding (R) (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j)
          (e (a ⊗ₜ[K] x)) =
          (E) (a ⊗ₜ[K] rangeEmbedding (RK)
            (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j) x) := by
  letI : AddCommGroup
      (Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j)) :=
    Submodule.addCommGroup («R» := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  let eR := CarterCoefficientComparisonActionR18.representationEquiv
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    ((hg).full b J hJ).disjoint ((hg).full b J hJ).product (rhoK) rho (eLower)
  let eK := RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j
  let eC := RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j
  have heK : IsIdempotentElem eK :=
    RationalHeckeCornerR2.rationalImage_idempotent n eA (RK) (alphaK) i j
  have heC : IsIdempotentElem eC :=
    RationalHeckeCornerR2.rationalImage_idempotent n eA (R) (alphaC) i j
  have hm : (cmp) (1 ⊗ₜ[K] eK) = eC :=
    rationalImage_comparison C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W data n eA i j
  have hmap : eR.toLinearEquiv.conj (eK.toLinearMap.baseChange ℂ) =
      eC.toLinearMap := by
    have hc := CarterFiniteModelCommutantR18.comparison_one_tmul_toLinearMap
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ eK
    exact hc.symm.trans (congrArg
      (fun T : Representation.IntertwiningMap (R) (R) => T.toLinearMap) hm)
  refine ⟨RepresentationRangeBaseChangeR19.rangeEquiv
    (RK) (R) eR eK heK eC heC hmap, ?_⟩
  intro a x
  exact RepresentationRangeBaseChangeR19.rangeEquiv_tmul
    (RK) (R) eR eK heK eC heC hmap a x

end Feit.CarterReturnRationalRangeR23

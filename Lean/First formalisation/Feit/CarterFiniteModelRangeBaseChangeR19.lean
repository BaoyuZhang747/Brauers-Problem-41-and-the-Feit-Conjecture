import Feit.CarterFiniteModelBlockInertiaR19
import Feit.MatrixPrimitiveScalarExtensionR19
import Feit.RepresentationRangeBaseChangeR19

/-! The primitive range of the SAME original rational idempotent extends to
the SAME complex primitive range, through the fixed coefficient comparison.
Both matrix indices and the ambient vector value are retained. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelRangeBaseChangeR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13 MatrixComponentScalarExtensionR19
open StandardMatrixProductCornerR2 MatrixComponentRangeR14
open RepresentationIdempotentCornerR2 MatrixProductRangeIrreducibilityR2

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
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (ext : CarterFiniteModelReturnWitnessR17.ExtensionWitness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "Mdl" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "CPC" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))


local notation "cmp" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (mat : CoxeterMatrix κ) (param : κ → ℚ)
  (eA : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
    MatrixProduct (K := ℚ) n)
  (Psi : CoxeterHeckePresentationR2.Algebra
    (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i => algebraMap ℚ (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (param i)) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
      Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))

local notation "αK" => HeckeRationalActionRecognitionR18.rationalEquiv Kc mat param (RK) Psi
local notation "φK" => RationalHeckeCornerR2.matrixDecomposition n eA (RK) (αK)
local notation "φC" => MatrixComponentScalarExtensionR19.matrixDecomposition
  Kc ℂ n (φK) (cmp)

local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
local notation "eLower" => Representation.Equiv.symm
  (lowerComparison F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := Kc) (M := G → Fin d → Kc)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))


theorem exists_rationalRangeEquiv (i : ι) (j : n i) :
    letI : AddCommGroup
        (Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i j)) :=
      Submodule.addCommGroup (R := MonoidAlgebra Kc G) (M := Representation.asModule (RK)) _
    ∃ e : Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (RationalHeckeCornerR2.rationalRangeRepresentation n eA (RK) (αK) i j))
      (rangeRepresentation (RC) (imageIdempotent n (RC) (φC) i j)),
      ∀ (a : ℂ)
        (x : Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i j)),
        rangeEmbedding (RC) (imageIdempotent n (RC) (φC) i j) (e (a ⊗ₜ[Kc] x)) =
          (E) (a ⊗ₜ[Kc] rangeEmbedding (RK)
            (RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i j) x) := by
  letI : AddCommGroup
      (Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i j)) :=
    Submodule.addCommGroup (R := MonoidAlgebra Kc G) (M := Representation.asModule (RK)) _
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  let eR := CarterCoefficientComparisonActionR18.representationEquiv
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    ((hg).full b J hJ).disjoint ((hg).full b J hJ).product (rhoK) rho (eLower)
  let eK := RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i j
  let eC := imageIdempotent n (RC) (φC) i j
  have heK : IsIdempotentElem eK :=
    RationalHeckeCornerR2.rationalImage_idempotent n eA (RK) (αK) i j
  have heC : IsIdempotentElem eC :=
    imageIdempotent_idempotent n (RC) (φC) i j
  have hm : eC = (cmp) (1 ⊗ₜ[Kc] eK) := by
    have hp := MatrixPrimitiveScalarExtensionR19.matrixDecomposition_standardIdempotent
      Kc ℂ n (φK) (cmp) i j
    have hi := RationalHeckeCornerR2.matrixIdempotent_eq_rationalImage
      n eA (RK) (αK) i j
    exact hp.trans (congrArg
      (fun T : Representation.IntertwiningMap (RK) (RK) => (cmp) (1 ⊗ₜ[Kc] T)) hi)
  have hmap : eR.toLinearEquiv.conj (eK.toLinearMap.baseChange ℂ) =
      eC.toLinearMap := by
    have hc := CarterFiniteModelCommutantR18.comparison_one_tmul_toLinearMap
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ eK
    exact hc.symm.trans (congrArg
      (fun T : Representation.IntertwiningMap (RC) (RC) => T.toLinearMap) hm.symm)
  refine ⟨RepresentationRangeBaseChangeR19.rangeEquiv
    (RK) (RC) eR eK heK eC heC hmap, ?_⟩
  intro a x
  exact RepresentationRangeBaseChangeR19.rangeEquiv_tmul
    (RK) (RC) eR eK heK eC heC hmap a x

end Feit.CarterFiniteModelRangeBaseChangeR19

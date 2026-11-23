import Feit.CarterInnerConstituentWitnessR23
import Feit.RationalConstituentGeneratorPowerCompR23
import Feit.CyclicComplexComparisonInjectiveR23
import Feit.CyclicComplexPowerLawR23

/-! The power law for a fixed original constituent payload. The same finite
extension, block correction, range equivalence and constituent are retained.
The literal original corrected operator is identified internally; there is
no supplied ambient operator equality and no existential choice of R or B. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFixedConstituentPowerR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open StandardMatrixProductCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14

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

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "K" => FiniteCyclotomicRealisation.field
  (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (ext :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes
        C hstruct.2.2.2.2.1 (hroot hstruct) J u hu)
    CarterFiniteModelReturnWitnessR17.ExtensionWitness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ext
local notation "cmp" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
local notation "DC" => CarterOriginalCorrectedPeriodR16.corrected C
  (And.left (And.right (And.right (And.right (And.right hstruct)))))
  (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z

variable {A ι : Type*} [Ring A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct («K» := ℚ) n)
  (alpha : (FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) ⊗[ℚ] A ≃ₐ[(FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))] Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection (LeviGeometry.full
        (original_geometry C hstruct hroot hlevi) b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection (LeviGeometry.full
        (original_geometry C hstruct hroot hlevi) b J hJ)))))
  (i : ι) (j : n i)
  {Vτ : Type*} [AddCommGroup Vτ] [Module (FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) Vτ]
  (tau : Representation (FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) G Vτ)
  (t : Representation.Equiv tau (rationalImage n eA (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection (LeviGeometry.full
        (original_geometry C hstruct hroot hlevi) b J hJ)))) alpha i j).range.toRepresentation)
  (B : (Matrix (n i) (n i) (FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))ˣ)
  (R : Representation (FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (CyclicAutomorphismAmbient.Ambient F.phi) Vτ)
  (eta : Irr G)
  (eEta : Representation.Equiv eta.realization.representation
    (IntegralReduction.baseChange (k := ℂ) tau))

local notation "Phi" => matrixDecomposition n eA (RK) alpha
local notation "jmap" => CyclicComplexComparisonInjectiveR23.rangeMap
  (Subrepresentation.toSubmodule (Representation.IntertwiningMap.range (RK) (RK)
    (rationalImage n eA (RK) alpha i j))) t.toLinearEquiv
local notation "q" => CyclicComplexGeneratorPowerR23.comparisonMap
  (jmap) eEta.toLinearEquiv (cmp)
local notation "Reta" => CyclicComplexConstituentExtensionR20.extension
  F.phi R tau eta.realization.representation eEta

theorem corrected_power_law (hinner : ∀ N : Matrix (n i) (n i) K,
    (U).val.comp ((component n (RK) (Phi) i N).toLinearMap.comp (U).inv) =
      (component n (RK) (Phi) i (B.val * N * B.inv)).toLinearMap)
  (hgen : ∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x)).val : CP) =
    (U).val (component n (RK) (Phi) i B.inv ((t x).val : CP)))

  (hBfour : B ^ 4 = 1) :
    CyclicComplexPowerLawR23.Holds (q) (Reta)
      (CyclicAutomorphismRepresentationR14.generatorElement F.phi) (DC) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes
      C hstruct.2.2.2.2.1 (hroot hstruct) J u hu)
  have rationalPower := RationalConstituentGeneratorPowerCompR23.generator_pow_apply_of_four_dvd
    («K» := K) (V := CP) (W := Vτ) (G := G) (ι := ι)
    (n := n) (eA := eA) (rho := (RK)) (alpha := alpha) (i := i) (j := j)
    (D := U) (B := B) (tau := tau) (t := t) (R := R)
    (g := CyclicAutomorphismRepresentationR14.generatorElement F.phi)
    (hinner := hinner) (hgen := hgen) hBfour
  have hcomparison : (cmp).conjRingEquiv ((U).val.baseChange ℂ) = (DC) := by
    exact CarterFiniteModelExtensionComparisonR18.extension_generator
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ext
  intro m hm x
  apply CyclicComplexGeneratorPowerR23.extension_generator_pow_apply
    F.phi R tau eta.realization.representation eEta (jmap) (cmp) (U).val (DC)
    hcomparison m ?_ x
  intro v
  exact rationalPower m hm v

end Feit.CarterFixedConstituentPowerR23

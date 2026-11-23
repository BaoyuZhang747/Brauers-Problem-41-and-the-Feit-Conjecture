import Feit.CarterFiniteModelBlockReflectionR19
import Feit.MatrixComponentAutomorphismInertiaR19

/-! An actual original complex constituent selects one index in the matrix
decomposition derived from the SAME rational splitting. Character inertia
fixes its full complex block, and faithful comparison reflects this to the
SAME coefficient-field block and the original extension generator. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelBlockInertiaR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13 MatrixComponentScalarExtensionR19
open StandardMatrixProductCornerR2 MatrixComponentRangeR14
open RepresentationIdempotentCornerR2 MatrixProductRangeIrreducibilityR2

private theorem unique_with_consequence {α : Type*} (P Q R : α → Prop)
    (h : ∃! i, P i ∧ Q i) (hr : ∀ i, Q i → R i) :
    ∃! i, P i ∧ Q i ∧ R i := by
  obtain ⟨i, hi, hunique⟩ := h
  refine ⟨i, ⟨hi.1, hi.2, hr i hi.2⟩, ?_⟩
  intro j hj
  exact hunique j ⟨hj.1, hj.2.1⟩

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


local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ext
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

theorem existsUnique_fixed_block (j₀ : ∀ i, n i) (η : Irr G)
    (f : Representation.IntertwiningMap η.realization.representation (RC))
    (hf : f ≠ 0) :
    ∃! i, Nonempty (Representation.Equiv η.realization.representation
        (rangeRepresentation (RC) (imageIdempotent n (RC) (φC) i (j₀ i)))) ∧
      (∀ (a : MulAut G) (Q : (Module.End ℂ CPC)ˣ),
        (∀ g : G, η (a g) = η g) →
        (∀ g : G, Q.val * (RC) g * Q.inv = (RC) (a g)) →
        Commute Q.val (component n (RC) (φC) i 1).toLinearMap) ∧
      ∀ (a : MulAut G) (Q : (Module.End ℂ CPC)ˣ),
        Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
          (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z →
        (∀ g : G, η (a g) = η g) →
        (∀ g : G, Q.val * (RC) g * Q.inv = (RC) (a g)) →
        Commute (U).val (component n (RK) (φK) i 1).toLinearMap := by
  refine unique_with_consequence _ _ _ ?_ ?_
  · exact MatrixComponentAutomorphismInertiaR19.existsUnique_fixed_component
      (RC) η n (φC) j₀ f hf
  · intro i hi a Q hQ hη hcov
    exact (CarterFiniteModelBlockReflectionR19.block_commute_iff
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl ext n mat param eA Psi Q hQ i).mpr (hi a Q hη hcov)

end Feit.CarterFiniteModelBlockInertiaR19

import Feit.CarterFiniteModelBlockInertiaR19
import Feit.CarterFiniteModelRangeBaseChangeR19

/-! The actual original ordinary constituent identifies the SAME rational
primitive K-range after scalar extension. The selected index and both complex
and K full-block inertia conclusions come from the same original witnesses. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelRationalConstituentR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13 MatrixComponentScalarExtensionR19
open StandardMatrixProductCornerR2 MatrixComponentRangeR14
open RepresentationIdempotentCornerR2 MatrixProductRangeIrreducibilityR2

private theorem unique_replace_first {ι : Type*} (P Q R : ι → Prop)
    (h : ∃! i, P i ∧ R i) (hpq : ∀ i, P i ↔ Q i) :
    ∃! i, Q i ∧ R i := by
  apply (existsUnique_congr (fun i => and_congr (hpq i) Iff.rfl)).mp
  exact h

private theorem equiv_nonempty_iff_of_exists
    {A H V W Z : Type*} [Semiring A] [Monoid H]
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid Z]
    [Module A V] [Module A W] [Module A Z]
    {rho : Representation A H V} {sigma : Representation A H W}
    {tau : Representation A H Z} (P : Representation.Equiv sigma tau → Prop)
    (he : ∃ e, P e) :
    Nonempty (Representation.Equiv rho tau) ↔
      Nonempty (Representation.Equiv rho sigma) := by
  obtain ⟨e, _⟩ := he
  constructor
  · rintro ⟨f⟩
    exact ⟨f.trans e.symm⟩
  · rintro ⟨f⟩
    exact ⟨f.trans e⟩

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

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := Kc) (M := G → Fin d → Kc)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))


theorem existsUnique_rational_constituent (j₀ : ∀ i, n i) (η : Irr G)
    (f : Representation.IntertwiningMap η.realization.representation (RC))
    (hf : f ≠ 0) :
    ∃! i,
      letI : AddCommGroup (Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i (j₀ i))) :=
        Submodule.addCommGroup (R := MonoidAlgebra Kc G) (M := Representation.asModule (RK)) _
      Nonempty (Representation.Equiv η.realization.representation
        (IntegralReduction.baseChange (k := ℂ)
          (RationalHeckeCornerR2.rationalRangeRepresentation n eA (RK) (αK) i (j₀ i)))) ∧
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
  have hs := CarterFiniteModelBlockInertiaR19.existsUnique_fixed_block
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl ext n mat param eA Psi j₀ η f hf
  refine unique_replace_first _ _ _ hs ?_
  intro i
  letI : AddCommGroup (Range (RK) (RationalHeckeCornerR2.rationalImage n eA (RK) (αK) i (j₀ i))) :=
    Submodule.addCommGroup (R := MonoidAlgebra Kc G) (M := Representation.asModule (RK)) _
  exact equiv_nonempty_iff_of_exists _
    (CarterFiniteModelRangeBaseChangeR19.exists_rationalRangeEquiv
      C hstruct hroot hlevi F J hJ u rho hirr Xi hext hB
      n mat param eA Psi i (j₀ i))

end Feit.CarterFiniteModelRationalConstituentR19

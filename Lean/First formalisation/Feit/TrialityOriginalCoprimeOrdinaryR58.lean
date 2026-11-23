import Mathlib.Init
import Feit.EvenDOriginalDLOperatorR57
import Feit.TrialityOriginalCoprimeSourceR50

/-! The ordinary comparison on the literal coprime normal coordinates.
The two equivalences are composites of the existing normal, torus and
original lower coordinates. The operator is the SAME published induction
on the original parabolic model. Actual parabolic and lower-inclusion
interpretation remains explicit; normal-radical comparison is separate. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
namespace Feit.TrialityOriginalCoprimeOrdinaryR58
open CharacterExtensions VirtualFiberProduct CyclicAutomorphismAmbient
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityCoprimeOriginalTransportR45

section Coordinates
variable {S L : Type} [Group S] [Fintype S] [Group L] [Finite L]
  (psi : MulAut S) (H : Subgroup (Ambient psi))
  (E : Subgroup (Ambient psi ⧸ normal psi))
  (u : actualUpper (normal psi) E) (huH : (u : Ambient psi) ∈ H)
  (eLower : (normal psi).subgroupOf H ≃* L)
local notation "N" => normal psi
local notation "a" => action N E u
local notation "b" => lowerAction N H E u huH
local notation "hab" => lowerAction_val N H E u huH
local notation "M" => actualTorus N H E
local notation "RN" => EvenDOriginalAmbientFibreR44.normal a
local notation "RH" => EvenDOriginalAmbientFibreR44.lower a M b hab

local instance rawFinite : Finite ((actualNormal N E) ⋊[a] (complement N E u)) :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm

/-- The actual original upper point, expressed as a multiplicative equivalence. -/
def originalUpperEquiv : RN ≃* S :=
  (EvenDOriginalAmbientFibreR44.normalEquiv a).symm.trans
    ((Subgroup.subgroupOfEquivOfLe (le_quotientPreimage N E)).trans
      (CyclicAutomorphismAmbient.normalEquiv psi).symm)

theorem originalUpperEquiv_apply (n : RN) :
    originalUpperEquiv psi E u n =
      TrialityOriginalCoprimeSourceR50.originalPoint psi E u n := by
  rfl

/-- The inverse of the three original lower character pullbacks. -/
def originalLowerEquiv : (RN).subgroupOf RH ≃* L :=
  (EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M b hab).symm.trans
    ((torusOriginal N H E).trans eLower)

theorem originalLowerEquiv_label (beta : Irr ((RN).subgroupOf RH)) :
    pullbackIrr (originalLowerEquiv psi H E u huH eLower).symm beta =
      TrialityOriginalCoprimeSourceR50.originalLabel psi H E u huH eLower beta := by
  apply Irr.ext
  intro l
  simp only [TrialityOriginalCoprimeSourceR50.originalLabel, pullbackIrr_apply]
  rfl
end Coordinates

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open EvenDOriginalDLOrdinaryR57 EvenDOriginalDLOperatorR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8
open HomogeneousQuotientTranslationsR8

section Geometry
variable {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  (D : Data k) (F : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (Egeo : ParabolicData (F := F0) D F hQuotient)
  [Fintype (fixedPoints k F)]
local instance lowerFinite : Finite (fixedPoints k Egeo.sigmaM) := Egeo.finiteLower
variable (psi : MulAut (fixedPoints k F)) (H : Subgroup (Ambient psi))
  (E : Subgroup (Ambient psi ⧸ normal psi))
  (u : actualUpper (normal psi) E) (huH : (u : Ambient psi) ∈ H)
  (eLower : (normal psi).subgroupOf H ≃* fixedPoints k Egeo.sigmaM)
  (r : ℕ) (hpower : D.psi ^ (r + 1) = F)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
  (cU : fixedPoints k Egeo.sigmaM → Aut D.U)
  (hcU : ∀ m, Normalizes k (i := D.i)
    (lowerPoint (F := F0) (K := k) D F hQuotient Egeo m) (cU m).hom)
local notation "N" => normal psi
local notation "a" => action N E u
local notation "b" => lowerAction N H E u huH
local notation "hab" => lowerAction_val N H E u huH
local notation "M" => actualTorus N H E
local notation "RN" => EvenDOriginalAmbientFibreR44.normal a
local notation "RH" => EvenDOriginalAmbientFibreR44.lower a M b hab

local instance geometricRawFinite : Finite ((actualNormal N E) ⋊[a] (complement N E u)) :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm

/-- The varying locus in precisely the existing original coprime coordinates. -/
def originalVarying : TrialityOriginalSkewSourceR50.SkewData k RN ((RN).subgroupOf RH) :=
  varying (F := F0) (K := k) D r F hpower hQuotient hProduct Egeo cU hcU
    (originalUpperEquiv psi E u) (originalLowerEquiv psi H E u huH eLower)

variable [IsAlgClosed k] [Algebra.IsAlgebraic F0 k]

-- Exclude only this name component from automated premise indexing.
-- Mathematical declaration, proof and explicit uses are unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "ordinary_on_original_coprime"

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_ORDINARY_STAGE 00_BEFORE_HEADER"
    (← IO.getStderr).flush

/-- The exact original ordinary equality is derived, not supplied.
The final caller uses its existing original lower map and actual parabolic. -/
theorem ordinary_on_original_coprime
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (P : PublishedSource (F := F0) (K := k)) (hSource : ConstructionInput P)
    {p : ℕ} [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput P C) (ell : CoefficientPrime p)
    (beta : Irr ((RN).subgroupOf RH)) :
    let V := originalVarying D F hQuotient Egeo psi H E u huH eLower r hpower hProduct cU hcU
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
        (TrialityOriginalSkewSourceR50.comparisonData V).targetAction)
      (beta : _ → ℂ) =
      TrialityOriginalCoprimeSourceR50.ordinary psi H E u huH eLower
        (P.induction (originalModel D r F hpower hQuotient Egeo)) beta := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_ORDINARY_STAGE 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  funext n
  have h := varying_ordinary (F := F0) (K := k)
    D r F hpower hQuotient hProduct Egeo cU hcU
    (originalUpperEquiv psi E u) (originalLowerEquiv psi H E u huH eLower)
    hBackground hDescent hOrbit P hSource hp C hSupport hIso hOrdinary ell beta n
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_ORDINARY_STAGE 20_AFTER_RETAINED_APPLICATION"
      (← IO.getStderr).flush
  simpa only [originalVarying, originalUpperEquiv_apply, originalLowerEquiv_label,
    TrialityOriginalCoprimeSourceR50.ordinary] using! h
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_ORDINARY_STAGE 30_AFTER_FINAL_CONVERSION"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_ORDINARY_STAGE 40_AFTER_DECLARATION"
    (← IO.getStderr).flush

end Geometry
end Feit.TrialityOriginalCoprimeOrdinaryR58

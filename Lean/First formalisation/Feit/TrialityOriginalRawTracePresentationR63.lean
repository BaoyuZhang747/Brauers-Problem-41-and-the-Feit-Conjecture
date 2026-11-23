import Mathlib.Init
import Feit.TrialityOriginalNormalDLR50

noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option pp.maxSteps 1000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 8

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.TrialityOriginalRawTracePresentationR63
open ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Change only the F/step/orbit presentation of the SAME original scheme
and its constructed normal translation action. This is equality transport,
with all quotient and point data fixed. -/
theorem original_raw_trace
    (k : Type) [Field k] [IsAlgClosed k] {p : ℕ}
    {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
    (D : TrialityOriginalPrimarySchemeSourceR50.SchemeData k N B)
    (Fmodel : End D.G) (stepModel : D.U ⟶ D.V)
    (Omodel : D.W.quotient ⟶ D.Q.quotient ⨯ D.R.quotient)
    (hF : Fmodel = D.F) (hStep : stepModel = D.step) (hO : Omodel = D.orbit)
    (hu : D.i ≫ Fmodel = stepModel ≫ D.j)
    (ho : D.W.quotientMap ≫ Omodel = Limits.prod.lift D.Q.quotientMap D.R.quotientMap)
    (hft : LocallyOfFiniteType
      (HomogeneousLangFiberR8.locus k D.Q D.R Fmodel stepModel hu Omodel).hom)
    (hqc : QuasiCompact
      (HomogeneousLangFiberR8.locus k D.Q D.R Fmodel stepModel hu Omodel).hom)
    (hd : IsClosedImmersion (pullback.diagonal
      (HomogeneousLangFiberR8.locus k D.Q D.R Fmodel stepModel hu Omodel).hom))
    (ha : ∀ n : N, D.point n ≫ Fmodel.hom.hom = D.point n)
    (hb : ∀ l : N.subgroupOf B,
      TrialityOriginalNormalTranslationR50.lowerPoint N B D l ≫ Fmodel.hom.hom =
        TrialityOriginalNormalTranslationR50.lowerPoint N B D l)
    (C : PublishedCompactSupport k p) (ell : CoefficientPrime p) :
    let Y : Geometry k := {
      obj := HomogeneousLangFiberR8.locus k D.Q D.R Fmodel stepModel hu Omodel
      locallyOfFiniteType := hft
      quasiCompact := hqc
      closedDiagonal := hd }
    let rho : (N × N.subgroupOf B) →* Aut Y.obj :=
      HomogeneousLangTranslationActionR8.action k D.i D.j D.Q D.R D.W
        Omodel ho Fmodel stepModel hu D.point
        (TrialityOriginalNormalTranslationR50.lowerPoint N B D)
        (TrialityOriginalNormalDLR50.radicalOnLower N B D)
        (TrialityOriginalNormalDLR50.imageOnLower N B D)
        (TrialityOriginalNormalDLR50.radical_normalizes N B D)
        (TrialityOriginalNormalDLR50.image_normalizes N B D) ha hb
    eulerTrace C Y ell rho =
      eulerTrace C (TrialityOriginalPrimarySchemeSourceR50.geometry N B D) ell
        (TrialityOriginalNormalDLR50.originalTranslation N B D) := by
  cases hF
  cases hStep
  cases hO
  rfl

end Feit.TrialityOriginalRawTracePresentationR63

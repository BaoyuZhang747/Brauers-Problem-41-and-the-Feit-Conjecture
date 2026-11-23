import Feit.EvenDOriginalOperatorGeometryR50
import Feit.FiniteBimoduleContractionEquivalenceR8

/-! The ordinary S times M coordinates on the SAME constructed initial
Lang target. The action is precomposition with the literal normal and
lower-normal equivalences; no second scheme, trace, or character is chosen.
The retained finite contraction theorem derives the normal-coordinate field
of R50 Input from a universal ordinary comparison in the original S/M
coordinates. This is only a coordinate application. It neither introduces
an abstract reductive oracle nor proves the general-parabolic ED51-S10/S11
source interpretation, reduced DL recognition, or fppf identification.
Those remain explicit INTERNAL obligations; normal radical comparison is
separate. No selected beta, sign or matching conclusion is a source input. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalOrdinaryCoordinatesR56
open CategoryTheory ClassicalCompactSupportInterfaceR8
open EvenDOriginalAmbientFibreR44 EvenDOriginalVirtualMatchedR44

variable {S B : Type} [Group S] [Finite S] [Group B] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)

local instance ambientFinite : Finite (A a) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

variable {k : Type} [Field k]
  (V : TrialityOriginalSkewSourceR50.SkewData k
    (normal a) ((normal a).subgroupOf (lower a M b hab)))

/-- Original finite coordinates acting on the exact current target scheme. -/
def originalAction : (S × M) →* Aut (TrialityOriginalSkewSourceR50.comparisonData V).target.obj :=
  (TrialityOriginalSkewSourceR50.comparisonData V).targetAction.comp
    ((normalEquiv a).prodCongr (lowerNormalEquiv a M b hab)).toMonoidHom

/-- The Euler trace has the same action values; no cohomology comparison is
needed because the geometry and fixed published construction are identical. -/
theorem euler_at {p : ℕ} (C : PublishedCompactSupport k p)
    (ell : CoefficientPrime p) (s : S) (m : M) :
    eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
      (originalAction a M b hab V) (s,m) =
    eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
      (TrialityOriginalSkewSourceR50.comparisonData V).targetAction
      (normalEquiv a s, lowerNormalEquiv a M b hab m) := rfl

private theorem contract_coordinates {p : ℕ} (X : Geometry k)
    (act : (normal a × (normal a).subgroupOf (lower a M b hab)) →* Aut X.obj)
    (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (beta : Irr M) (n : normal a) :
    FiniteBimoduleContractionR8.contract (eulerTrace C X ell act)
      (lowerCharacter a M b hab beta : _ → ℂ) n =
    FiniteBimoduleContractionR8.contract
      (eulerTrace C X ell (act.comp
        ((normalEquiv a).prodCongr (lowerNormalEquiv a M b hab)).toMonoidHom))
      (beta : M → ℂ) ((normalEquiv a).symm n) := by
  have ht : ∀ n m, eulerTrace C X ell act (n,m) =
      eulerTrace C X ell (act.comp
        ((normalEquiv a).prodCongr (lowerNormalEquiv a M b hab)).toMonoidHom)
        ((normalEquiv a).symm n, (lowerNormalEquiv a M b hab).symm m) := by
    intro n m
    obtain ⟨s,rfl⟩ := (normalEquiv a).surjective n
    obtain ⟨t,rfl⟩ := (lowerNormalEquiv a M b hab).surjective m
    simp only [MulEquiv.symm_apply_apply]
    rfl
  have hLower : (lowerCharacter a M b hab beta :
      (normal a).subgroupOf (lower a M b hab) → ℂ) =
      fun m => beta ((lowerNormalEquiv a M b hab).symm m) := by
    funext m
    exact VirtualFiberProduct.pullbackIrr_apply
      (lowerNormalEquiv a M b hab).symm beta m
  rw [hLower]
  exact FiniteBimoduleContractionEquivalenceR8.of_trace_equiv
    (normalEquiv a).symm (lowerNormalEquiv a M b hab).symm
    (eulerTrace C X ell act)
    (eulerTrace C X ell (act.comp
      ((normalEquiv a).prodCongr (lowerNormalEquiv a M b hab)).toMonoidHom))
    ht (beta : M → ℂ) n

/-- The inverse-right sum and lower character use the SAME lower equivalence.
The cardinal and every summand are reindexed by the retained theorem. -/
theorem normal_contraction {p : ℕ} (C : PublishedCompactSupport k p)
    (ell : CoefficientPrime p) (beta : Irr M) (n : normal a) :
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
        (TrialityOriginalSkewSourceR50.comparisonData V).targetAction)
      (lowerCharacter a M b hab beta : _ → ℂ) n =
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
        (originalAction a M b hab V)) (beta : M → ℂ) ((normalEquiv a).symm n) := by
  exact contract_coordinates a M b hab
    (TrialityOriginalSkewSourceR50.comparisonData V).target
    (TrialityOriginalSkewSourceR50.comparisonData V).targetAction C ell beta n

/-- Construct R50's normal-coordinate ordinary field from the universal
original-coordinate comparison. The latter is deliberately still a visible
internal source-instantiation obligation, not a new background theorem. -/
def operatorInput
    (series : Set (Irr M))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (raw : EvenDOriginalOrdinaryPreimageR48.RawSource
      (normal a) (lower a M b hab) ⊤)
    (varying : TrialityOriginalSkewSourceR50.SkewData raw.k
      (normal a) ((normal a).subgroupOf (lower a M b hab)))
    (hSupport : SupportInput raw.C) (hIso : IsomorphismTransportInput raw.C)
    (hOrdinary : ∀ beta : Irr M,
      FiniteBimoduleContractionR8.contract
        (eulerTrace raw.C (TrialityOriginalSkewSourceR50.comparisonData varying).target
          raw.ell (originalAction a M b hab varying)) (beta : M → ℂ) =
        fun s => (R beta.closureValue s : ℂ))
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract raw.normalTrace
        (lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace raw.C (TrialityOriginalSkewSourceR50.comparisonData varying).source
            raw.ell (TrialityOriginalSkewSourceR50.comparisonData varying).sourceAction)
          (lowerCharacter a M b hab beta : _ → ℂ) n) :
    EvenDOriginalOperatorGeometryR50.Input a M b hab series R where
  raw := raw
  varying := varying
  support := hSupport
  iso := hIso
  ordinary := by
    intro beta _
    funext n
    exact (normal_contraction a M b hab varying raw.C raw.ell beta n).trans
      (congrFun (hOrdinary beta) ((normalEquiv a).symm n))
  radical := hRadical

end Feit.EvenDOriginalOrdinaryCoordinatesR56

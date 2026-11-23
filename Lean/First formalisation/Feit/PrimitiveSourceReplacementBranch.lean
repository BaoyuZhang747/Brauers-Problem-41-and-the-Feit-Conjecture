import Feit.LadischCliffordRestriction
import Feit.LadischDerivedCharacter
import Feit.LadischChiefSection
import Feit.PrimitiveChiefSource
import Feit.MatchedRealizationPullback
import Feit.LadischNormalBaseReturn

/-!
# The source branch from the actual replacement data

The selected original chief factor determines the derived normal group in V,
its center quotient, the actual transitive action and the nilpotent outer
quotient. The Clifford/Mackey correspondents and their arbitrary homogeneous
multiplicity are constructed from the given replacement character. Their
derived character has a proved faithful central character and V-invariance.

The source hypothesis then constructs an actual matched pair. Its original
ambient action is recovered from its recorded action image, and the proved
normal-base return produces a proper subgroup of the original group.
Neither a correspondent, a derived character, a matched pair nor a field
descent conclusion is among the hypotheses of the endpoint below.
-/

noncomputable section
namespace Feit.PrimitiveSourceReplacementBranch

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  (E : SolvableResidualChiefFactor.Data G)
  {η₀ : OrdinaryIrreducibleCharacter E.Z}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data E.Z η₀ Z η)

attribute [local instance] LadischReplacement.Data.normal_V

/-- The complete local source branch on the actual forward residual. All
character and component constructions are internal; the published Clifford
and Brauer inputs and the local cyclotomic source remain explicit. -/
theorem field_descent [Group.IsNilpotent (G ⧸ solvableResidual G)]
    (hClifford : CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hBrauer : BrauerRealisationInput D.V)
    (hsource : HasCyclotomicSource E.simpleFactor)
    (Ξ : OrdinaryIrreducibleCharacter A)
    (τ : OrdinaryIrreducibleCharacter (D.forwardSubgroup (solvableResidual G))) (v : ℕ)
    (hΞη : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ))
    (hres : ∀ l : D.forwardSubgroup (solvableResidual G),
      Ξ.character (l : A) = (v : ℂ) * τ.character l)
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    ∃ J : Subgroup G, J < ⊤ ∧
      ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field ≤ ψ.field := by
  letI := E.replacementSection_perfect D
  obtain ⟨R⟩ := D.exists_cliffordRestriction (E.replacementUpper D)
    (E.replacement_Z_le_upper D) hClifford Ξ τ v hΞη hres
  let θ : OrdinaryIrreducibleCharacter (E.replacementNormal D) :=
    D.derivedCharacterInV (E.replacementUpper D) (E.replacement_Z_le_upper D)
      (E.replacementSection_centerless D) R.tauOne
  have hθ : ∀ a : D.V, ∀ n : E.replacementNormal D,
      θ.character (conjugationAction (E.replacementNormal D) a n) = θ.character n :=
    D.derivedCharacterInV_invariant (E.replacementUpper D) (E.replacement_Z_le_upper D)
      (E.replacementSection_centerless D) R.tauOne R.xi v R.homogeneous
  have hfaithful : Function.Injective θ.centralCharacter :=
    D.derivedCharacterInV_centralCharacter_injective (E.replacementUpper D)
      (E.replacement_Z_le_upper D) (E.replacementSection_centerless D)
      R.tauOne R.tauOne_above
  obtain ⟨T, hT⟩ := hsource
  obtain ⟨P⟩ := PrimitiveActionSource.exists_matchedPair
    (E.replacementNormal D) (E.replacementCentral D) (E.replacementCentral_centralizes D)
    (E.replacementOuterDomainEquiv D) T.cover E.simpleFactor.nonabelian
    (E.replacementCenterQuotientEquiv D) θ hθ hfaithful ⟨0, E.positive⟩
    (E.replacement_permutation_transitive D ⟨0, E.positive⟩) hT
  have hhomogeneous : ∀ n : D.normalBaseChief (E.replacementUpper D),
      R.xi.character (n : D.V) =
        (v : ℂ) * (θ.pullbackOfEquiv P.normalEquiv).character (P.normalEquiv.symm n) := by
    intro n
    rw [P.original_normal_trace (E.replacementNormal D)]
    exact D.derivedCharacterInV_homogeneous (E.replacementUpper D)
      (E.replacement_Z_le_upper D) (E.replacementSection_centerless D)
      R.tauOne R.xi v R.homogeneous n
  obtain ⟨_, J, hJ, _, ψ, hψ⟩ := D.component_original_return
    (E.replacementUpper D) P.pair P.normalEquiv.symm
    (P.originalAmbientAction (E.replacementNormal D))
    (P.originalAmbientAction_compatible (E.replacementNormal D))
    (E.replacement_Z_le_upper D) hBrauer R.xi v hhomogeneous R.xi_above
    Ξ R.xi_induced χ hχΞ
  exact ⟨J, hJ, ψ, hψ⟩

end Feit.PrimitiveSourceReplacementBranch

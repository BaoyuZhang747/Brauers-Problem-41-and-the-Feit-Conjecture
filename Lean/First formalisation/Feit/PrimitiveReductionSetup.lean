import Feit.BKNTPrimitiveInputs
import Feit.SolvableResidualChiefFactor
import Feit.NilpotentPrimitiveLinear
import Feit.LadischPrimitiveTransport

/-!
# The first branches and actual replacement setup of the primitive reduction

The nonnilpotent quotient branch uses the precise published BKNT Step 1.
The nilpotent branch cannot have trivial residual, by the checked primitive
linearity theorem. The residual and its chief factor are then constructed.
The two compatible actual constituents supply the hypotheses of the exact
Ladisch input. These theorems do not assume a primitive descent conclusion.
-/

noncomputable section
namespace Feit.PrimitiveReductionSetup

open PrimitiveHomogeneous SolvableResidualChiefFactor LadischReplacement

variable {G : Type} [Group G] [Finite G]

/-- Either the first published branch already gives the desired proper
subgroup, or the actual nontrivial chief factor and nilpotent quotient remain. -/
theorem reduction_or_chief
    (hStep : BKNT.SolvableQuotientStepInput.{0})
    (hClifford : CliffordInertiaInductionInput (G := G))
    (hStructure : ChiefFactorStructure.FiniteCharacteristicallySimpleInput.{0})
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) (hd : 1 < χ.degree) :
    (∃ H : Subgroup G, H < ⊤ ∧ ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field = ψ.field) ∨
      ∃ D : SolvableResidualChiefFactor.Data G, Group.IsNilpotent (G ⧸ solvableResidual G) := by
  classical
  by_cases hnil : Group.IsNilpotent (G ⧸ solvableResidual G)
  · have hR : solvableResidual G ≠ ⊥ := by
      intro he
      let := hnil
      let : Group.IsNilpotent (G ⧸ (⊥ : Subgroup G)) :=
        Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq he)
      let : Group.IsNilpotent G := Group.nilpotent_of_mulEquiv QuotientGroup.quotientBot
      exact not_primitive_of_nilpotent_nonlinear hClifford χ hd hp
    obtain ⟨D⟩ := SolvableResidualChiefFactor.exists_data G hStructure hR
    exact Or.inr ⟨D, hnil⟩
  · obtain ⟨R⟩ := BKNT.reduction_of_residual_quotient hStep G hnil χ hp hd
    exact Or.inl ⟨R.subgroup, lt_top_iff_ne_top.mpr R.proper, R.character, R.field_eq⟩

/-- The chosen chief subgroup receives the invariant lower constituent,
the compatible residual constituent, their exact positive multiplicities,
and an actual finite Ladisch replacement supplied by the named input. -/
theorem exists_replacement_over_chief
    (D : SolvableResidualChiefFactor.Data G)
    (hClifford : CliffordInertiaInductionInput (G := G))
    (hLadisch : LadischReplacementInput G)
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) :
    ∃ η₀ : OrdinaryIrreducibleCharacter D.Z,
      ∃ τ₀ : OrdinaryIrreducibleCharacter (solvableResidual G), ∃ u v : ℕ,
        0 < u ∧ 0 < v ∧
        (∀ z : D.Z, χ.character (z : G) = (u : ℂ) * η₀.character z) ∧
        (∀ l : solvableResidual G, χ.character (l : G) = (v : ℂ) * τ₀.character l) ∧
        IsInvariant D.Z η₀ ∧
        Irr.LiesAbove D.Z.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ) ∧
        Irr.LiesAbove (Subgroup.inclusion D.strict.le)
          (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ₀) ∧
        ∃ (n : ℕ) (groupA : Group (Fin n)), letI := groupA
          ∃ (Z : Subgroup (Fin n)) (normalZ : Z.Normal), letI := normalZ
            ∃ η : OrdinaryIrreducibleCharacter Z,
              Nonempty (LadischReplacement.Data D.Z η₀ Z η) := by
  obtain ⟨η₀, τ₀, u, v, hu, hv, hZ, hR, hinv, _, hχ, _, hτ⟩ :=
    PrimitiveConstituentTower.exists_compatible_constituents hClifford
      D.Z (solvableResidual G) D.strict.le χ hp
  exact ⟨η₀, τ₀, u, v, hu, hv, hZ, hR, hinv, hχ, hτ, hLadisch D.Z η₀ hinv⟩

end Feit.PrimitiveReductionSetup

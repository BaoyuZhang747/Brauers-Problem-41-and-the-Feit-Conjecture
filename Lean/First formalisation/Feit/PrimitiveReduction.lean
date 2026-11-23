import Feit.PrimitiveReductionSetup
import Feit.PrimitiveBKNTChiefBranch
import Feit.PrimitiveSourceReplacementBranch
import Feit.BKNTInductiveCondition

/-!
# Primitive reduction on the original finite group

This is the endpoint of `red:primitive`. The residual, actual chief factor,
compatible normal constituents, replacement characters, and both alternative
branches are constructed by the checked preceding modules. In particular,
no primitive descent conclusion, matched-pair outcome, or replacement
correspondent is an input to this theorem.

The named background inputs are the precise published results of BKNT,
Isaacs, Robinson, Ladisch, and Brauer already reviewed in their source modules.
The semantic endpoint uses the actual BKNT inductive-condition certificate,
with its implication to Theorem 4.3 kept as a separate published input.
-/

noncomputable section
namespace Feit.PrimitiveReduction

open LadischReplacement

/-- The primitive reduction using the two exact branch certificates.
Every new construction in the manuscript's reduction is internal. -/
theorem field_descent_of_branch_inputs
    (hStep : BKNT.SolvableQuotientStepInput.{0})
    (hClifford : ∀ (A : Type) [Group A] [Finite A],
      CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hStructure : ChiefFactorStructure.FiniteCharacteristicallySimpleInput.{0})
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    (G : Type) [Group G] [Finite G]
    (hLadisch : LadischReplacementInput G)
    (hbranches : CompositionFactorBranchInputs G)
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) (hd : 1 < χ.degree) :
    ∃ H : Subgroup G, H < ⊤ ∧
      ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field ≤ ψ.field := by
  classical
  rcases PrimitiveReductionSetup.reduction_or_chief hStep
      (hClifford G).toInductionInput hStructure χ hp hd with hdone | ⟨E, hnil⟩
  · obtain ⟨H, hH, ψ, hψ⟩ := hdone
    exact ⟨H, hH, ψ, hψ.le⟩
  · obtain ⟨η₀, τ₀, u, v, hu, hv, hZ, hR, hinv, hχη, hτη,
        n, groupA, Z, normalZ, η, ⟨D⟩⟩ :=
      PrimitiveReductionSetup.exists_replacement_over_chief E
        (hClifford G).toInductionInput hLadisch χ hp
    letI := groupA
    letI := normalZ
    obtain ⟨Ξ, τ, hΞχ, _, hΞη, _, hres, _⟩ :=
      D.exists_replacement_characters (solvableResidual G) E.strict.le
        χ hχη τ₀ hτη v hv hR
    rcases E.branch_of_compositionFactorInputs hbranches with hBKNT | hsource
    · obtain ⟨H, hH, ψ, hψ⟩ := PrimitiveBKNTChiefBranch.field_descent E D
        (hClifford (Fin n)) hBKNT Ξ τ v hΞη hres χ hΞχ.symm
      exact ⟨H, hH, ψ, hψ.le⟩
    · letI := hnil
      exact PrimitiveSourceReplacementBranch.field_descent E D
        (hClifford (Fin n)) (hBrauer D.V) hsource Ξ τ v hΞη hres χ hΞχ.symm

/-- `red:primitive` with the manuscript's actual semantic alternatives on
nonabelian composition factors and only named published background inputs. -/
theorem field_descent
    (hStep : BKNT.SolvableQuotientStepInput.{0})
    (hClifford : ∀ (A : Type) [Group A] [Finite A],
      CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hStructure : ChiefFactorStructure.FiniteCharacteristicallySimpleInput.{0})
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    (hBKNT : BKNT.Theorem43FromInductiveInput.{0})
    (G : Type) [Group G] [Finite G]
    (hLadisch : LadischReplacementInput G)
    (h : ∀ S : NonabelianFiniteSimpleGroup.{0}, SimpleGroups.IsCompositionFactor G S →
      BKNT.HasInductiveFeitCertificate S ∨ HasCyclotomicSource S)
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) (hd : 1 < χ.degree) :
    ∃ H : Subgroup G, H < ⊤ ∧
      ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field ≤ ψ.field :=
  field_descent_of_branch_inputs hStep hClifford hStructure hBrauer G hLadisch
    (BKNT.compositionFactorBranchInputs_of_semantic_alternatives hBKNT G h) χ hp hd

end Feit.PrimitiveReduction

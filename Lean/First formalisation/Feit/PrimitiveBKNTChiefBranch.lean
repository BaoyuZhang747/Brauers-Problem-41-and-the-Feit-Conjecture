import Feit.PrimitiveBKNTReplacementBranch
import Feit.ReplacementBKNTTransitivity
import Feit.SolvableResidualChiefFactor
import Feit.LadischPrimitiveTransport

/-!
# The BKNT branch for the actual solvable-residual chief factor

The actual chief data and the published replacement determine the intermediate
subgroup, its centerless section, its simple direct-power quotient, and the
transitive action of the center centralizer. All these inputs to the checked
replacement branch are constructed here; none is an extra branch premise.
-/

noncomputable section

namespace Feit.PrimitiveBKNTChiefBranch

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  (E : SolvableResidualChiefFactor.Data G)
  {η₀ : OrdinaryIrreducibleCharacter E.Z}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data E.Z η₀ Z η)

attribute [local instance] LadischReplacement.Data.normal_V

local notation "L" => D.forwardSubgroup (solvableResidual G)
local notation "K" => D.chiefGroup L

/-- The replacement chief section is centerless by the actual simple-power
isomorphism supplied by the original chief data. -/
theorem replacementSection_centerless : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥ :=
  ReplacementBKNTTransitivity.section_centerless E.factor_nonabelian
    E.Z (solvableResidual G) Z D.quotientEquiv E.quotientEquiv

/-- The actual center quotient of the replacement chief group, with the
same factors and the same positive number of coordinates as the original. -/
def chiefQuotientEquiv : K ⧸ Subgroup.center K ≃* (Fin E.power.d → E.simpleFactor.Carrier) :=
  ReplacementBKNTTransitivity.quotientEquiv E.factor_nonabelian
    E.Z (solvableResidual G) E.strict.le Z D.V D.quotientEquiv
    D.V_sup_Z D.intersection_centralizes_V E.quotientEquiv

/-- Original-group chief minimality, actual quotient transport, and `A = VZ`
derive transitivity of the center centralizer on the literal factor preimages. -/
theorem chief_centralizer_transitive :
    BKNT.CentralizerTransitive K E.power.d (chiefQuotientEquiv E D) := by
  intro i j
  obtain ⟨v, hv⟩ := ReplacementBKNTTransitivity.factorPreimage_transitive
    E.factor_nonabelian E.Z (solvableResidual G) E.strict.le Z D.V D.quotientEquiv
    D.V_sup_Z D.intersection_centralizes_V E.quotientEquiv E.action_simple i j
  refine ⟨⟨(v : A), ?_⟩, hv⟩
  rw [D.bknt_centralizer_eq_V L (D.le_forwardSubgroup (solvableResidual G))
    (replacementSection_centerless E D)]
  exact v.property

/-- The actual chief-factor BKNT branch. Only the named Clifford/BKNT
background inputs and the original replacement characters are supplied;
the factor geometry, transitivity and both correspondents are derived. -/
theorem field_descent
    (hClifford : CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hBKNT : BKNT.Theorem43Input E.simpleFactor.Carrier)
    (Ξ : OrdinaryIrreducibleCharacter A) (τ : OrdinaryIrreducibleCharacter L) (v : ℕ)
    (hΞη : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ))
    (hres : ∀ l : L, Ξ.character (l : A) = (v : ℂ) * τ.character l)
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    ∃ J : Subgroup G, J < ⊤ ∧ ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field = ψ.field :=
  PrimitiveBKNTReplacementBranch.field_descent D L hClifford hBKNT
    E.factor_nonabelian (D.le_forwardSubgroup (solvableResidual G))
    (replacementSection_centerless E D) E.power.d E.positive (chiefQuotientEquiv E D)
    (chief_centralizer_transitive E D) Ξ τ v hΞη hres χ hχΞ

end Feit.PrimitiveBKNTChiefBranch

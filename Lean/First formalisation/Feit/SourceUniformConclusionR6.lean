import Feit.SourceSelectorMatchedPairR2
import Feit.LinearDeterminantRestrictionR4
import Feit.UnitaryDeterminantRestrictionR4

/-! OPEN TARGETS for round08 Proposition 6.2, uniform_staircases.tex 10--30.
These definitions state the required actual conclusion; they are not inputs
and no inhabitant or theorem establishing them is asserted. The prescribed
character, whole automorphism stabilizer, actual matched-pair representations,
both field equalities and the characteristic-two individual-field assertion
are retained. The source coset/rho, selection, all-element projector upper
bound, nonzero selected value, and same-selector realization obligations are
listed separately in work/resume6/ci/uniform-obligation-contract.json.

In particular a theorem about the stabilizer of a constituent SET cannot
be used as a proof of the individual-field clause below. -/

noncomputable section
namespace Feit.SourceUniformConclusionR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

/-- The literal required conclusion for one original constituent. The
realization transports the actual normal group and the full character
stabilizer, and its lower character belongs to its actual proper intersection.
This proposition is an open proof target, never an assumed literature input. -/
def ConstituentConclusion {N : Type} [Group N] (χ : Irr N) (r p : ℕ) : Prop :=
  ∃ P : CyclotomicMatchedPairRealization N χ.realization
      χ.realization.automorphismStabilizer,
    P.pair.alpha.field = χ.field ⊔ cyclotomicField p ∧
    P.pair.alpha.field = cyclotomicField r ⊔ cyclotomicField p ∧
    (p = 2 → χ.field = cyclotomicField r ∧ P.pair.alpha.field = cyclotomicField r)

/-- The all-constituent quantifier in Proposition 6.2 for the original GL rho.
Its uniform-coset hypothesis is to be instantiated using the separately
constructed original support and proved geometric character identification. -/
def LinearConclusion (F : Type) [Field F] [Finite F] (n : ℕ)
    (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ)) (r p : ℕ) : Prop :=
  ∀ χ : Irr (Matrix.SpecialLinearGroup (Fin n) F),
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ rho → ConstituentConclusion χ r p

/-- The same target for the actual standard GU/SU groups and literal inclusion. -/
def UnitaryConclusion (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)
    (rho : Irr (standardGU F K hquad n)) (r p : ℕ) : Prop := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact ∀ χ : Irr (standardSU F K hquad n),
    Irr.LiesAbove (toGU F K hquad n) χ rho → ConstituentConclusion χ r p

end Feit.SourceUniformConclusionR6

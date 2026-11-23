import Feit.FiniteCyclotomicRealisation
import Feit.IntegralRepresentationScalarExtension
import Feit.StableIntegralLatticeScalarExtension
import Mathlib.RingTheory.Flat.Localization

/-! Actual integral representations attached to a prescribed ordinary
character. The stable lattice is constructed by the finite orbit-span proof;
its fraction-field scalar extension recovers the prescribed representation.
Its residue reduction is the literal tensor representation used by the
Jordan--Hölder coefficient API. No lattice-independence or Brauer-character
decomposition identity is asserted in this module. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open scoped TensorProduct

variable {G : Type*} [Group G] [Finite G]
  {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)
  (O : Type*) [CommRing O] [Algebra O R.field]

def integralLattice : StableIntegralLattice O R.representation :=
  stableIntegralLattice O R.representation

abbrev integralModule := (R.integralLattice O).toSubrepresentation.toSubmodule

def integralRepresentation : Representation O G (R.integralModule O) :=
  (R.integralLattice O).integralRepresentation

instance integralModule_finite : Module.Finite O (R.integralModule O) :=
  (R.integralLattice O).moduleFinite

/-- This applies to the ring of integers, and to the coefficient DVR used
for reduction, through its actual flat epimorphic fraction-field map. -/
def integralScalarExtensionEquiv [Algebra.IsEpi O R.field] [Module.Flat O R.field] :
    Representation.Equiv
      (IntegralReduction.baseChange (k := R.field) (R.integralRepresentation O))
      R.representation :=
  (R.integralLattice O).scalarExtensionEquiv

/-- The integral realization recovers the originally prescribed complex
representation by actual equivalences after the two coefficient extensions. -/
def integralComplexEquiv [Algebra.IsEpi O R.field] [Module.Flat O R.field] :
    Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (IntegralReduction.baseChange (k := R.field) (R.integralRepresentation O)))
      χ.representation :=
  ((IntegralReduction.baseChangeEquiv (R.integralScalarExtensionEquiv O)).trans
    (IntegralReduction.coordinateBaseChangeEquiv R.representation)).trans R.equivalence.symm

/-- For an actual fraction field the required flatness and epimorphism are
theorems, so no additional module-theoretic input remains. -/
def fractionFieldComplexEquiv [IsDomain O] [IsFractionRing O R.field] :
    Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (IntegralReduction.baseChange (k := R.field) (R.integralRepresentation O)))
      χ.representation := by
  letI : Module.Flat O R.field := IsLocalization.flat R.field (nonZeroDivisors O)
  exact R.integralComplexEquiv O

/-- The actual ring-of-integers realization is obtained without a supplied
lattice or a claim of integral matrix coordinates in the original basis. -/
def ringOfIntegersComplexEquiv :
    Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (IntegralReduction.baseChange (k := R.field)
          (R.integralRepresentation (NumberField.RingOfIntegers R.field))))
      χ.representation :=
  R.fractionFieldComplexEquiv (NumberField.RingOfIntegers R.field)

variable (k : Type*) [CommRing k] [Algebra O k]

def reducedRepresentation : Representation k G (k ⊗[O] R.integralModule O) :=
  (R.integralLattice O).reduction k

instance reduction_finite : Module.Finite k (k ⊗[O] R.integralModule O) :=
  (R.integralLattice O).reduction_finite k

theorem reducedRepresentation_eq :
    R.reducedRepresentation O k =
      IntegralReduction.baseChange (k := k) (R.integralRepresentation O) := rfl

/-- Restriction of the same integral realization commutes literally with
reduction; no independently chosen subgroup lattice is substituted. -/
theorem reduction_comp {H : Type*} [Group H] (j : H →* G) :
    ((R.integralLattice O).comp j).reduction k =
      (R.reducedRepresentation O k).comp j := rfl

end Feit.FiniteCyclotomicRealisation

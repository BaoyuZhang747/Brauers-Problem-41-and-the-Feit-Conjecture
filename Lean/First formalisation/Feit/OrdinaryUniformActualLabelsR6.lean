import Feit.OrdinaryUniformTorusLabelR6

/-! The literal uniform coset construction specialized to the actual split
and inverse Frobenius of F. The scalar labels have proved weighted rank;
the genuine dual labels use the same whole-unit psi as the manuscript.
No semisimple-class interpretation of the associated character is assumed.
The GU field K and embedding e belong to the subsequent actual character
consumer and are not changed by this scalar construction. -/

noncomputable section
namespace Feit.OrdinaryUniformActualLabelsR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

def linearScalarLabel (hstable : Stable (scalarFrobenius F L) k lam) :
    LinearScalarLabels F L (rank k a) :=
  labels (scalarFrobenius F L) k lam hstable a F p ψ hkp ha

def unitaryScalarLabel (hstable : Stable (inverseFrobenius F L) k lam) :
    UnitaryScalarLabels F L (rank k a) :=
  labels (inverseFrobenius F L) k lam hstable a F p ψ hkp ha

def linearDualLabel (hstable : Stable (scalarFrobenius F L) k lam) :
    LinearLabels F L (rank k a) :=
  linearLabelsEquiv F L p ψ (rank k a)
    (linearScalarLabel F L p ψ k hkp lam a ha hstable)

def unitaryDualLabel (hstable : Stable (inverseFrobenius F L) k lam) :
    UnitaryLabels F L (rank k a) :=
  unitaryLabelsEquiv F L p ψ (rank k a)
    (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)

end Feit.OrdinaryUniformActualLabelsR6

import Feit.OrdinaryUnitaryDatumPairR6
import Feit.OrdinaryKernelSelectedPairInertiaR6

/-! The actual graded-datum stabilizer lies in the actual inertia of the
selected original signed-SU constituent. Pair preservation is proved from
the matrix datum, and fixedness of the selected character from uniqueness.
The original total eta multiplicity one remains explicitly OPEN. No inertia
membership, determinant comparison, correction or pair-class count is input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnitaryDatumInertiaR6
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryAmbientDeterminantR3
open CenteredUnitaryDatumCorrectionR3 OrdinaryUnitaryDatumPairR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

local instance : Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)
  (rho : Irr (unitarySubgroup F K hquad lengths))
  (theta : Irr (specialUnitarySubgroup F K hquad lengths))

include hl hp in
theorem datum_stabilizer_le_inertia
    (htotal : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
      ((rho : _ → ℂ) ∘ specialUnitaryInclusion F K hquad lengths ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
    (htheta : Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) theta rho)
    (heta : Irr.LiesAbove (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p) theta) :
    MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths) ≤
      DeterminantRestrictionCountsR4.inertia (ambientDet F K hquad lengths)
        (specialUnitaryInclusion F K hquad lengths) (inclusion_injective F K hquad lengths)
        (determinant_ker F K hquad lengths) theta := by
  intro g hg
  apply OrdinaryKernelSelectedPairInertiaR6.pairStabilizer_le_inertia
    (ambientDet F K hquad lengths) (specialUnitaryInclusion F K hquad lengths)
    (inclusion_injective F K hquad lengths) (determinant_ker F K hquad lengths)
    (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p)
    rho theta htotal htheta heta
  exact datum_stabilizer_mem_pair F K hquad lengths p hl hp ⟨g, hg⟩

end Feit.OrdinaryUnitaryDatumInertiaR6

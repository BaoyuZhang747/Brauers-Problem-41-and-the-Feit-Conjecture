import Feit.OrdinaryKernelSelectedPairInertiaR6
import Feit.SourceLinearStaircaseIsotypicR3
import Feit.LinearDeterminantRestrictionR4

/-! The actual centered GL datum stabilizer fixes the actual selected SL
constituent. Its already proved action on the source U1/eta pair is identified
with literal kernel conjugation. Original total eta multiplicity one remains
OPEN; the occurrence and selection hypotheses concern actual irreducibles.
No length-one string or conclusion about the whole inertia is assumed. -/

noncomputable section
namespace Feit.OrdinaryLinearDatumInertiaR6
open CenteredJordanSumR2

variable (K : Type) [Field K] [Finite K]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

local notation "GL" => (Matrix (Index lengths) (Index lengths) K)ˣ
local notation "SL" => Matrix.SpecialLinearGroup (Index lengths) K
local notation "delta" => (Matrix.GeneralLinearGroup.det : GL →* Kˣ)
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)

theorem conjugation_eq (g : GL) :
    OrdinaryKernelSelectedPairInertiaR6.conjugationHom delta j
        Matrix.SpecialLinearGroup.toGL_injective
        (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index lengths)) g =
      LinearMatrixConjugationR3.specialLinear g := by
  apply MulEquiv.ext
  intro u
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [OrdinaryKernelSelectedPairInertiaR6.conjugation_original,
    LinearMatrixConjugationR3.toGL_specialLinear]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem datum_stabilizer_mem_pair (s : CenteredLinearPairStabilizerR3.stabilizer K lengths) :
    OrdinaryKernelSelectedPairInertiaR6.conjugationHom delta j
        Matrix.SpecialLinearGroup.toGL_injective
        (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index lengths)) s.val ∈
      EmbeddedPairAutomorphismsR3.pairStabilizer
        (SourceLinearStaircaseIsotypicR3.upper K lengths)
        (SourceLinearStaircaseIsotypicR3.eta K lengths p) := by
  rw [conjugation_eq]
  exact CenteredLinearEmbeddedPairR3.stabilizer_mem_pair K lengths p s

theorem datum_stabilizer_le_inertia (rho : Irr GL) (theta : Irr SL)
    (htotal : characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta K lengths p :
        SourceLinearStaircaseIsotypicR3.upper K lengths → ℂ)
      ((rho : GL → ℂ) ∘ j ∘ (SourceLinearStaircaseIsotypicR3.upper K lengths).subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho)
    (heta : Irr.LiesAbove (SourceLinearStaircaseIsotypicR3.upper K lengths).subtype
      (SourceLinearStaircaseIsotypicR3.eta K lengths p) theta) :
    CenteredLinearPairStabilizerR3.stabilizer K lengths ≤
      LinearDeterminantRestrictionR4.inertia K (Index lengths) theta := by
  intro g hg
  apply OrdinaryKernelSelectedPairInertiaR6.pairStabilizer_le_inertia delta j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index lengths))
    (SourceLinearStaircaseIsotypicR3.upper K lengths)
    (SourceLinearStaircaseIsotypicR3.eta K lengths p) rho theta htotal htheta heta
  exact datum_stabilizer_mem_pair K lengths p ⟨g, hg⟩

end Feit.OrdinaryLinearDatumInertiaR6

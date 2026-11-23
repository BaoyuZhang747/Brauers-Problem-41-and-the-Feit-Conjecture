import Feit.OrdinaryLinearGeneratorPairsR6
import Feit.LiftedPairFactorizationR6
import Feit.OrdinarySelectedResidualInertiaR6
import Feit.OrdinaryInertiaKernelCorrectionR6
import Feit.OrdinaryGradedStabilizerImageR6
import Feit.StandardLinearGenerationR3

/-! A selected actual SL character has the full inner-times-pair supplement
once its literal constituent count equals the actual graded determinant-image
index. The generated automorphism factor is constructed from actual generator
lifts and pair transport. Total eta multiplicity one forces its GL factor into
inertia; the index correction then constructs the required SL inner factor.
The source consumers discharge the count equality, while total1 remains OPEN.
No pair factorization, inertia correction or InnerProduct conclusion is assumed.
Full generation uses only the existing separately approved quotient-generation
input and its actual perfectness, simple-quotient and dimension hypotheses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryLinearSelectedSupplementR6
open CenteredJordanSumR2 CenteredLinearEmbeddedPairR3
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

variable (K : Type) [Field K] [Finite K]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

local notation "GL" => (Matrix (Index lengths) (Index lengths) K)ˣ
local notation "SL" => Matrix.SpecialLinearGroup (Index lengths) K
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)
local notation "delta" => (Matrix.GeneralLinearGroup.det : GL →* Kˣ)
local notation "hker" => GeneralLinearDeterminantQuotientR3.determinant_ker K (Index lengths)
local notation "c" => OrdinaryKernelSelectedPairInertiaR6.conjugationHom delta j
  Matrix.SpecialLinearGroup.toGL_injective hker
local notation "U" => SourceLinearStaircaseIsotypicR3.upper K lengths
local notation "eta" => SourceLinearStaircaseIsotypicR3.eta K lengths p

theorem generated_lift_factor (alpha : MulAut SL)
    (halpha : alpha ∈ StandardLinearAutomorphismsR3.generated K (Index lengths) p) :
    LiftedPairFactorizationR6.HasLiftPairFactor j c (pair K lengths p) alpha :=
  LiftedPairFactorizationR6.closure_hasLiftPairFactor j
    Matrix.SpecialLinearGroup.toGL_injective c
    (OrdinaryKernelSelectedPairInertiaR6.conjugation_original delta j
      Matrix.SpecialLinearGroup.toGL_injective hker)
    (pair K lengths p) (StandardLinearAutomorphismsR3.generators K (Index lengths) p)
    (OrdinaryLinearGeneratorPairsR6.generators_lift_factor K lengths p) alpha halpha

variable [Nonempty (Index lengths)]
  (rho : Irr (Matrix (Index lengths) (Index lengths) K)ˣ)
  (theta : Irr (Matrix.SpecialLinearGroup (Index lengths) K))
  (htotal : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta K lengths p :
      SourceLinearStaircaseIsotypicR3.upper K lengths → ℂ)
    ((rho : (Matrix (Index lengths) (Index lengths) K)ˣ → ℂ) ∘
      Matrix.SpecialLinearGroup.toGL ∘ (SourceLinearStaircaseIsotypicR3.upper K lengths).subtype) = 1)
  (htheta : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta rho)
  (heta : Irr.LiesAbove (SourceLinearStaircaseIsotypicR3.upper K lengths).subtype
    (SourceLinearStaircaseIsotypicR3.eta K lengths p) theta)
  (hcount : Nat.card {xi : Irr (Matrix.SpecialLinearGroup (Index lengths) K) //
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL xi rho} =
    (OrdinaryGradedStabilizerImageR6.linearDeterminant K lengths).range.index)

include htotal htheta heta hcount in
theorem generated_exists_inner_pair_factor (alpha : MulAut SL)
    (halpha : alpha ∈ StandardLinearAutomorphismsR3.generated K (Index lengths) p)
    (hfixed : Irr.automorphism alpha theta = theta) :
    ∃ n : SL, ∃ beta : lowerAutomorphisms theta U eta,
      alpha = MulAut.conj n * (beta : MulAut SL) := by
  obtain ⟨E, hE, g, b, hfactor⟩ := generated_lift_factor K lengths p alpha halpha
  have hginertia := (OrdinarySelectedResidualInertiaR6.pair_factor_fixed_and_inertia
    delta j Matrix.SpecialLinearGroup.toGL_injective hker U eta rho theta
    htotal htheta heta g alpha b.val hfactor hfixed b.property).2
  obtain ⟨n, s, hns⟩ := OrdinaryInertiaKernelCorrectionR6.exists_kernel_mul_of_constituent_count
    delta j Matrix.SpecialLinearGroup.toGL_injective hker Matrix.GeneralLinearGroup.det_surjective
    rho theta htheta (CenteredLinearPairStabilizerR3.stabilizer K lengths)
    (OrdinaryLinearDatumInertiaR6.datum_stabilizer_le_inertia K lengths p rho theta
      htotal htheta heta) hcount g hginertia
  let n0 := (DeterminantRestrictionCountsR4.kernelEquiv delta j
    Matrix.SpecialLinearGroup.toGL_injective hker).symm n
  have hn0 : j n0 = (n : GL) := DeterminantRestrictionCountsR4.kernelEquiv_symm_val
    delta j Matrix.SpecialLinearGroup.toGL_injective hker n
  have hcinner : c (j n0) = MulAut.conj n0 := by
    rw [OrdinaryLinearDatumInertiaR6.conjugation_eq]
    apply MulEquiv.ext
    intro x
    exact LinearMatrixConjugationR3.specialLinear_inner n0 x
  have hfactor' : alpha = MulAut.conj n0 * (c (s : GL) * (b : MulAut SL)) := by
    rw [← hn0] at hns
    rw [hfactor, hns, map_mul, hcinner, mul_assoc]
  have hpair : c (s : GL) * (b : MulAut SL) ∈ pair K lengths p :=
    (pair K lengths p).mul_mem
      (OrdinaryLinearDatumInertiaR6.datum_stabilizer_mem_pair K lengths p s) b.property
  have hnfix : MulAut.conj n0 ∈ automorphisms theta :=
    inner_le_automorphisms theta ⟨n0, rfl⟩
  have hres := (automorphisms theta).mul_mem ((automorphisms theta).inv_mem hnfix)
    (show alpha ∈ automorphisms theta from hfixed)
  rw [hfactor', inv_mul_cancel_left] at hres
  exact ⟨n0, ⟨c (s : GL) * (b : MulAut SL), ⟨hpair, hres⟩⟩, hfactor'⟩

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Index lengths) K)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K (Index lengths))]
  (hdim : 3 ≤ Fintype.card (Index lengths))

include htotal htheta heta hcount hKL hdim in
theorem full_innerProduct : InnerProduct (automorphisms theta)
    (lowerAutomorphisms theta U eta) := by
  intro alpha
  apply generated_exists_inner_pair_factor K lengths p rho theta htotal htheta heta hcount
    alpha.val _ alpha.property
  rw [StandardLinearGenerationR3.generated_eq_top hKL p K (Index lengths) hdim]
  exact Subgroup.mem_top _

end Feit.OrdinaryLinearSelectedSupplementR6

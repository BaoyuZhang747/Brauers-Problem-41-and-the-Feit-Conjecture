import Feit.OrdinaryUnitaryGeneratedPairR6
import Feit.OrdinarySelectedResidualInertiaR6
import Feit.OrdinaryUnitaryDatumInertiaR6
import Feit.OrdinaryInertiaKernelCorrectionR6
import Feit.CenteredUnitaryDeterminantSurjectiveR6

/-! Selection turns the literal GU-times-pair factorization into the actual
inner-SU supplement for a fixed irreducible character. The original total
eta multiplicity is one. The generic counting hypothesis is the literal
number of rho constituents equals the proved datum determinant-image index;
the source-family consumers derive that equality. Neither residual inertia,
kernel correction nor the desired InnerProduct is a hypothesis. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnitarySelectedSupplementR6
open OrdinaryUnitaryGeneratedPairR6 OrdinaryUnitaryDatumPairR6
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryAmbientDeterminantR3
open CenteredUnitaryDatumCorrectionR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)

local instance : Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (rho : Irr (unitarySubgroup F K hquad lengths))
  (theta : Irr (specialUnitarySubgroup F K hquad lengths))
  (htotal : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths → ℂ)
    ((rho : unitarySubgroup F K hquad lengths → ℂ) ∘
      specialUnitaryInclusion F K hquad lengths ∘
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype) = 1)
  (htheta : Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) theta rho)
  (heta : Irr.LiesAbove (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths).subtype
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p) theta)
  (hcount : Nat.card {xi : Irr (specialUnitarySubgroup F K hquad lengths) //
      Irr.LiesAbove (specialUnitaryInclusion F K hquad lengths) xi rho} =
    ((ambientDet F K hquad lengths).comp
      (MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths)).subtype).range.index)

include hl hp htotal htheta heta hcount in
theorem fixed_generated_factor (hsize : 0 < ∑ s, lengths s)
    (alpha : MulAut (specialUnitarySubgroup F K hquad lengths))
    (hgenerated : alpha ∈ generated F K hquad lengths)
    (hfixed : Irr.automorphism alpha theta = theta) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ b : lowerAutomorphisms theta
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
        (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p),
      alpha = MulAut.conj n * b.val := by
  obtain ⟨E, hE, g, b, hfactor⟩ := generated_hasLiftPairFactor F K hquad lengths p alpha hgenerated
  have hg := (OrdinarySelectedResidualInertiaR6.pair_factor_fixed_and_inertia
    (ambientDet F K hquad lengths) (specialUnitaryInclusion F K hquad lengths)
    (inclusion_injective F K hquad lengths) (determinant_ker F K hquad lengths)
    _ _ rho theta htotal htheta heta g alpha b.val hfactor hfixed b.property).2
  obtain ⟨n, s, hns⟩ := OrdinaryInertiaKernelCorrectionR6.exists_kernel_mul_of_constituent_count
    (ambientDet F K hquad lengths) (specialUnitaryInclusion F K hquad lengths)
    (inclusion_injective F K hquad lengths) (determinant_ker F K hquad lengths)
    (CenteredUnitaryDeterminantSurjectiveR6.ambientDet_surjective F K hquad lengths hsize)
    rho theta htheta _
    (OrdinaryUnitaryDatumInertiaR6.datum_stabilizer_le_inertia F K hquad lengths p hl hp
      rho theta htotal htheta heta) hcount g hg
  obtain ⟨v, hv⟩ := (determinant_ker F K hquad lengths).le n.property
  have hinner : conjugationHom F K hquad lengths n.val = MulAut.conj v := by
    apply MulEquiv.ext
    intro u
    apply inclusion_injective F K hquad lengths
    rw [conjugation_original]
    change _ = specialUnitaryInclusion F K hquad lengths (v * u * v⁻¹)
    rw [map_mul, map_mul, map_inv, hv]
  let beta := conjugationHom F K hquad lengths s.val * b.val
  have hbeta : beta ∈ pair F K hquad lengths p :=
    (pair F K hquad lengths p).mul_mem
      (datum_stabilizer_mem_pair F K hquad lengths p hl hp s) b.property
  have heq : alpha = MulAut.conj v * beta := by
    rw [hfactor, hns, map_mul, hinner, mul_assoc]
  have ha : alpha ∈ automorphisms theta := hfixed
  have hn : MulAut.conj v ∈ automorphisms theta := inner_le_automorphisms theta ⟨v, rfl⟩
  have hbf := (automorphisms theta).mul_mem ((automorphisms theta).inv_mem hn) ha
  rw [heq, inv_mul_cancel_left] at hbf
  exact ⟨v, ⟨beta, ⟨hbeta, hbf⟩⟩, heq⟩

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (∑ s, lengths s))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (∑ s, lengths s))]
  (hn : 3 ≤ ∑ s, lengths s)

include hl hp htotal htheta heta hcount hKL hn in
theorem character_innerProduct :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p)) := by
  intro alpha
  exact fixed_generated_factor F K hquad lengths p hl hp rho theta htotal htheta heta hcount
    (by omega) alpha.val (by rw [generated_eq_top F K hquad lengths hKL hn]; trivial) alpha.property

include hl hp htotal htheta heta hcount hKL hn in
theorem character_normal_sup_lower :
    normal (automorphisms theta) ⊔ lower (automorphisms theta) (lowerAutomorphisms theta
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p)) = ⊤ :=
  normal_sup_lower _ _ (inner_le_automorphisms theta)
    (character_innerProduct F K hquad lengths p hl hp rho theta htotal htheta heta hcount hKL hn)

end Feit.OrdinaryUnitarySelectedSupplementR6

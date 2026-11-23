import Feit.StandardSpecialUnitaryAutomorphismsR3
import Feit.EmbeddedPairAutomorphismsR3

/-! The original unitary Heisenberg character on its actual standard-SU
image. The constructed scalar-corrected field action belongs to the literal
subgroup-character stabilizer, by the proved raw action and eta invariance. -/

noncomputable section
namespace Feit.CenteredStandardUnitaryPairR3
open CenteredStandardSpecialUnitaryR3 CenteredUnitarySemilinearPairsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryThetaRadicalR3
open CenteredUnitaryHeisenbergR3 CenteredUnitaryNoncentralR3
open FiniteFieldAutomorphismRestrictionR3 EmbeddedPairAutomorphismsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (hp : ∀ s, 0 < lengths s)
    (τ : K ≃+* K) (c : S → normOneUnits F K hquad)

def residualAutomorphism : MulAut (standardSU F K hquad (∑ s, lengths s)) :=
  ((standardSpecialUnitaryEquiv F K hquad lengths).symm.trans
    (residualSpecialUnitary F K hquad lengths τ hp c)).trans
      (standardSpecialUnitaryEquiv F K hquad lengths)

theorem residualAutomorphism_equiv
    (u : CenteredUnitaryTransvectionsR3.specialUnitarySubgroup F K hquad lengths) :
    residualAutomorphism F K hquad lengths hp τ c (standardSpecialUnitaryEquiv F K hquad lengths u) =
      standardSpecialUnitaryEquiv F K hquad lengths (residualSpecialUnitary F K hquad lengths τ hp c u) := by
  simp only [residualAutomorphism, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

theorem residualAutomorphism_inclusion (u : upper F K hquad lengths) :
    upperInclusion F K hquad lengths (residualFiltration F K hquad lengths τ hp c 1 zero_lt_one u) =
      residualAutomorphism F K hquad lengths hp τ c (upperInclusion F K hquad lengths u) := by
  change standardSpecialUnitaryEquiv F K hquad lengths
    (toSpecialUnitary F K hquad lengths 1 zero_lt_one
      (residualFiltration F K hquad lengths τ hp c 1 zero_lt_one u)) =
    residualAutomorphism F K hquad lengths hp τ c (standardSpecialUnitaryEquiv F K hquad lengths
      (toSpecialUnitary F K hquad lengths 1 zero_lt_one u))
  rw [residualAutomorphism_equiv]
  congr 1

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev pair : Subgroup (MulAut (standardSU F K hquad (∑ s, lengths s))) :=
  pairStabilizer (upperImage F K hquad lengths) (upperEta F K hquad lengths p)

theorem residual_mem_pair : residualAutomorphism F K hquad lengths hp τ c ∈ pair F K hquad lengths p := by
  apply mem_of_equiv (upperImage F K hquad lengths) (upperEta F K hquad lengths p)
    (upperEquiv F K hquad lengths) (eta F K hquad lengths p) (upperEta_original F K hquad lengths p)
    (residualAutomorphism F K hquad lengths hp τ c)
    (residualFiltration F K hquad lengths τ hp c 1 zero_lt_one)
  · exact residualAutomorphism_inclusion F K hquad lengths hp τ c
  · exact CenteredUnitarySemilinearPairsR3.eta_invariant F K hquad lengths τ hp c p
      (baseAlgEquiv F K τ p) (compatible F K τ p)

end Feit.CenteredStandardUnitaryPairR3


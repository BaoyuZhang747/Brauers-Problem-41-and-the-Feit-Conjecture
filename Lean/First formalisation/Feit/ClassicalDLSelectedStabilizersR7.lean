import Feit.ClassicalDLSelectedNormalizerR7
import Feit.ClassicalDLPairedStabilizersR7

/-! The SAME selected beta simultaneously satisfies signed induction,
value-field containment, actual algebraic-normalizer criterion and every
actual paired-action stabilizer comparison with a conjugate dual parameter.
Only exact registered OLD universal inputs occur. Actual parameter/character
series hypotheses remain the ordinary manuscript's hypotheses. -/

noncomputable section
namespace Feit.ClassicalDLSelectedStabilizersR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
  (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem exists_unique_beta (D : BlockDatum F L)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (hCA : fullAlgebraicCentralizerContained F L D s)
    (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃! beta : Irr (rationalGroup F L D true),
      beta∈series p psi U D true s ∧
      (∀g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀(g : rationalGroup F L D false),
        algebraicallyNormalizes (F:=F) (L:=L) D g →
        ∀a : MulAut (rationalGroup F L D true),
          (∀m,(a m).val=g.val*m.val*g.val⁻¹) →
          (Irr.automorphism a beta=beta ↔g.val∈rationalGroup F L D true)) ∧
      (∀A : PairedBlockAction F L p D,
        (∃x : rationalDual F L D true,x*s*x⁻¹=(A.dualAction true).symm s) →
        (Irr.automorphism (A.primalAction false) chi=chi ↔
          Irr.automorphism (A.primalAction true) beta=beta)) := by
  obtain ⟨beta,hbeta,hunique⟩ := ClassicalDLSelectedNormalizerR7.exists_unique_beta
    F L p psi U hSigned hGalois hPartition hConjugacy hEquivariance hNormalizer hLift
    D s hs hC hCA chi hchi
  refine ⟨beta,⟨hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2,?_⟩,?_⟩
  · intro A hconj
    exact ClassicalDLPairedStabilizersR7.fixed_iff_of_conjugate
      F L p psi U hConjugacy hEquivariance hCovariance hSigned
      D A s hs hC chi hchi beta hbeta.1 hbeta.2.1 hconj
  · intro beta' hbeta'
    exact hunique beta' ⟨hbeta'.1,hbeta'.2.1,hbeta'.2.2.1,hbeta'.2.2.2.1⟩

end Feit.ClassicalDLSelectedStabilizersR7

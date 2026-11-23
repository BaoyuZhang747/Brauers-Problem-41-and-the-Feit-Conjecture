import Feit.ClassicalDLSeriesNormalizerR7
import Feit.ClassicalBlockRelativeInnerActionR7

/-! Actual algebraic Levi-normalizer character theorem in the rational
SL/SU group. The universal OLD relative-Weyl lift supplies a dual normalizer;
the proved matrix construction supplies its paired action and transformed
semisimplicity. No paired action, preserved-series premise or source-specific
relative-normalizer representative is assumed by the final theorem. -/

noncomputable section
namespace Feit.ClassicalDLActualNormalizerR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 GeneralLinearWeightCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))

include hclosed hp hchar hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem fixed_iff_mem (D : BlockDatum F L)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (hCA : fullAlgebraicCentralizerContained F L D s)
    (beta : Irr (rationalGroup F L D true))
    (hbeta : beta∈series p psi U D true s)
    (g : rationalGroup F L D false)
    (hnorm : algebraicallyNormalizes (F:=F) (L:=L) D g)
    (a : MulAut (rationalGroup F L D true))
    (hsquare : ∀m,(a m).val=g.val*m.val*g.val⁻¹) :
    Irr.automorphism a beta=beta ↔g.val∈centralizer (Fin D.n) D.weight L := by
  obtain ⟨x,hx,hrel⟩ := hLift D g hnorm
  let A := ClassicalBlockRelativeInnerActionR7.pairedAction F L p D g x hrel
  have ha : a=A.primalAction true := by
    apply MulEquiv.ext
    intro m
    apply Subtype.ext
    exact (hsquare m).trans
      (ClassicalBlockRelativeInnerActionR7.primal_square F L p D g x hrel true m).symm
  rw [ha]
  exact ClassicalDLSeriesNormalizerR7.fixed_normalizer_iff F L p psi U
    hPartition hConjugacy hEquivariance hNormalizer D s hs hC hCA g A
    (ClassicalBlockRelativeInnerActionR7.primal_square F L p D g x hrel true) hnorm
    (ClassicalBlockRelativeInnerActionR7.inverse_dual_semisimple F L p D g x hrel true s hs)
    beta hbeta

include hclosed hp hchar hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem fixed_iff_lower (D : BlockDatum F L)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (hCA : fullAlgebraicCentralizerContained F L D s)
    (beta : Irr (rationalGroup F L D true))
    (hbeta : beta∈series p psi U D true s)
    (g : rationalGroup F L D false)
    (hnorm : algebraicallyNormalizes (F:=F) (L:=L) D g)
    (a : MulAut (rationalGroup F L D true))
    (hsquare : ∀m,(a m).val=g.val*m.val*g.val⁻¹) :
    Irr.automorphism a beta=beta ↔g.val∈rationalGroup F L D true := by
  rw [fixed_iff_mem F L p psi U hPartition hConjugacy hEquivariance hNormalizer hLift
    D s hs hC hCA beta hbeta g hnorm a hsquare]
  change g.val∈centralizer (Fin D.n) D.weight L ↔
    (g.val∈rationalGroup F L D false ∧g.val∈centralizer (Fin D.n) D.weight L)
  exact ⟨fun h=>⟨g.property,h⟩,fun h=>h.2⟩

end Feit.ClassicalDLActualNormalizerR7

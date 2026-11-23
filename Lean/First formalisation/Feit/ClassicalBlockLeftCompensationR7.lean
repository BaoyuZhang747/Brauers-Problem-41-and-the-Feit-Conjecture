import Feit.ClassicalBlockDiagonalActionR7

/-! Actual LEFT regular-Levi compensation of any paired block action.
The primal action becomes conjugation by l followed by the given action;
the dual action is unchanged. No separate diagonal or outer fixedness of
the selected character is assumed. -/

noncomputable section
namespace Feit.ClassicalBlockLeftCompensationR7
open Matrix GeneralLinearWeightCentralizerR6 ClassicalBlockInnerGeometryR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (l : MatrixGL L D.n)
  (hl : l∈centralizer (Fin D.n) D.weight L)
  (hfixed : matrixFrobenius F L D.n D.permutation D.graph l=l)
  (p : ℕ) (A : PairedBlockAction F L p D)

theorem word_product (a : MatrixGL L D.n) (w : Equiv.Perm (Fin D.n))
    (b : Bool) (f : L ≃+* L) :
    matrixWord F L D (l*a) w b f=MulAut.conj l*matrixWord F L D a w b f := by
  unfold matrixWord
  rw [map_mul,mul_assoc]

def pairedAction : PairedBlockAction F L p D where
  exponent := A.exponent
  coefficient := A.coefficient
  powerEquation := A.powerEquation
  permutation := A.permutation
  fibers := A.fibers
  graph := A.graph
  primalInner := l*A.primalInner
  dualInner := A.dualInner
  primalInner_mem := (centralizer (Fin D.n) D.weight L).mul_mem hl A.primalInner_mem
  dualInner_mem := A.dualInner_mem
  primal_commutes := by
    rw [word_product]
    have hc := conj_commutes_of_fixed _ l hfixed
    change (MulAut.conj l*matrixWord F L D A.primalInner A.permutation A.graph A.coefficient)*
        matrixFrobenius F L D.n D.permutation D.graph=
      matrixFrobenius F L D.n D.permutation D.graph*
        (MulAut.conj l*matrixWord F L D A.primalInner A.permutation A.graph A.coefficient)
    rw [mul_assoc,A.primal_commutes.eq,←mul_assoc,hc.eq,mul_assoc]
  dual_commutes := A.dual_commutes
  primalAction lower := (ClassicalBlockDiagonalActionR7.pairedAction F L D l hl hfixed p).primalAction lower*
    A.primalAction lower
  primal_square lower x := by
    change ((ClassicalBlockDiagonalActionR7.pairedAction F L D l hl hfixed p).primalAction lower
      (A.primalAction lower x)).val=_
    rw [ClassicalBlockDiagonalActionR7.primal_square,A.primal_square,word_product]
    rfl
  dualAction := A.dualAction
  dual_square := A.dual_square

theorem primal_action (lower : Bool) :
    (pairedAction F L D l hl hfixed p A).primalAction lower=
      (ClassicalBlockDiagonalActionR7.pairedAction F L D l hl hfixed p).primalAction lower*
        A.primalAction lower := rfl

theorem primal_square (lower : Bool) (x : rationalGroup F L D lower) :
    ((pairedAction F L D l hl hfixed p A).primalAction lower x).val=
      l*(A.primalAction lower x).val*l⁻¹ :=
  ClassicalBlockDiagonalActionR7.primal_square F L D l hl hfixed p lower (A.primalAction lower x)

theorem dual_action (lower : Bool) :
    (pairedAction F L D l hl hfixed p A).dualAction lower=A.dualAction lower := rfl

variable [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)

include hp hchar hConjugacy hEquivariance in
theorem series_preserved (lower : Bool) (s : rationalDual F L D lower)
    (hs : semisimple F L D s.val)
    (hconj : ∃x : rationalDual F L D lower,x*s*x⁻¹=(A.dualAction lower).symm s) :
    ∀chi : Irr (rationalGroup F L D lower),chi∈series p psi U D lower s ↔
      Irr.automorphism ((pairedAction F L D l hl hfixed p A).primalAction lower) chi∈series p psi U D lower s :=
  ClassicalDLPairedStabilizersR7.series_preserved_of_conjugate F L p psi U hConjugacy hEquivariance
    D (pairedAction F L D l hl hfixed p A) lower s hs hconj

variable (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hSigned : SignedSeriesBijectionInput p psi U)

include hp hchar hConjugacy hEquivariance hCovariance hSigned in
theorem fixed_iff (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s))
    (beta : Irr (rationalGroup F L D true)) (hbeta : beta∈series p psi U D true s)
    (heq : ∀g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ))
    (hconj : ∃x : rationalDual F L D true,x*s*x⁻¹=(A.dualAction true).symm s) :
    Irr.automorphism ((pairedAction F L D l hl hfixed p A).primalAction false) chi=chi ↔
      Irr.automorphism ((pairedAction F L D l hl hfixed p A).primalAction true) beta=beta :=
  ClassicalDLPairedStabilizersR7.fixed_iff_of_conjugate F L p psi U hConjugacy hEquivariance hCovariance hSigned
    D (pairedAction F L D l hl hfixed p A) s hs hC chi hchi beta hbeta heq hconj

end Feit.ClassicalBlockLeftCompensationR7

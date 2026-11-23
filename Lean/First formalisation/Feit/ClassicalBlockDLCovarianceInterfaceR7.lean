import Feit.ClassicalBlockDLEquivarianceInterfaceR7

/-!
UNAPPROVED DEFINITION-ONLY DRAFT. No inhabitant or consumer.

This is a consequence of Ruhstorfer Lemma 2.23 (printed 564-565), which
transports P and its unipotent radical, together with Geck--Malle Theorem
3.3.8 and hypothesis 3.3.7(4) (printed 240). Our actual ambient algebraic
group is SL_n with a linear or unitary type-A Frobenius, so it has none of
the excluded components 2E6, E7, E8. The argument applies also when q=2;
it does not use a connected-centre assertion for SL_n.

The fixed published induction in the registered core is therefore the
SAME operator for P and its transported parabolic. Only the literal
PairedBlockAction is allowed. Its finite actions are pinned to the
actual block-stabilizing matrix word, including inner, permutation,
graph and nonnegative prime-power coefficient factors.

The registration/source interpretation must retain the actual algebraic
closure of finite F in prime characteristic p and the SAME fixed U/psi.
Unused section binders may be omitted by Lean; that omission never
enlarges the permitted old-source interpretation.
-/

noncomputable section
namespace Feit.ClassicalBlockDLCovarianceInterfaceR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)

/-- SAME-R inverse-pullback covariance for actual type-A block words.
No fixed series or chosen beta/chi equation is an input. -/
def DLAutomorphismCommutationInput : Prop :=
  ∀ (D : BlockDatum F L) (A : PairedBlockAction F L p D)
    (beta : Irr (rationalGroup F L D true)) (g : rationalGroup F L D false),
    U.induction D (fun m => beta.closureValue ((A.primalAction true).symm m)) g =
      U.induction D beta.closureValue ((A.primalAction false).symm g)

end Feit.ClassicalBlockDLCovarianceInterfaceR7

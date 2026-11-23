import Feit.ClassicalBlockRationalDLInterfaceR7
import Feit.MatrixPermutationConjugationR3

/-!
UNAPPROVED DEFINITION-ONLY DRAFT. No old input inhabitant or consumer.

This sibling uses literal type-A block coordinates, not arbitrary paired
finite automorphisms. A geometric word is block-inner times an actual
permutation, optional inverse transpose, and entrywise p^k Frobenius.
The dual word uses the INVERSE permutation. Its pullback/pushforward maps
on the actual type-A lattices agree, up to the displayed inner block maps.
All ambient Frobenius commutation and finite restriction squares are explicit.

Ruhstorfer Definition2.11 and Section2.9 (printed561,564-565) supply the
series covariance. The convention Irr.automorphism is inverse pullback;
the semisimple parameter therefore travels by the INVERSE dual map.

The relative-normalizer relation below is the literal inverse block
permutation relation. The universal lift is the surjectivity consequence
of the rational relative-Weyl ANTI-isomorphism used in the proof of
Ruhstorfer Lemma4.3 (printed573). Corollary2.13 itself supplies stable
rational Levi-conjugacy classes, not that anti-isomorphism statement.
No selected semisimple element, series, chi, beta or desired correction
occurs in the relative-normalizer lift type.

SAME-R automorphism covariance is intentionally not asserted here: the
published Lemma2.23 transports the unipotent radical U to sigma(U).
Any use with the same chosen R still owes its precise parabolic transport
or independence argument. Source same-e dual coordinates still owe the
actual block-preserving reversal and quotient/torus transport to the core's
inverse-e model; no finite-point bijection substitutes for that map.
-/

noncomputable section
open scoped Classical
namespace Feit.ClassicalBlockDLEquivarianceInterfaceR7
open Matrix GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- Literal bijective algebraic matrix word; powerEquation below forces
the coefficient automorphism to be actual nonnegative p-power Frobenius. -/
def matrixWord (D : BlockDatum F L) (l : MatrixGL L D.n)
    (w : Equiv.Perm (Fin D.n)) (b : Bool) (f : L ≃+* L) :
    MulAut (MatrixGL L D.n) :=
  MulAut.conj l * WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L w b f

/-- Concrete dual-compatible algebraic words and their actual restrictions.
The block-inner matrices need not have determinant one: this includes
diagonal actions on SL and on its determinant-one block Levi. -/
structure PairedBlockAction (p : ℕ) (D : BlockDatum F L) where
  exponent : ℕ
  coefficient : L ≃+* L
  powerEquation : ∀ x : L, coefficient x = x ^ (p ^ exponent)
  permutation : Equiv.Perm (Fin D.n)
  fibers : ∀ i j, D.weight (permutation i)=D.weight (permutation j) ↔ D.weight i=D.weight j
  graph : Bool
  primalInner : MatrixGL L D.n
  dualInner : MatrixGL L D.n
  primalInner_mem : primalInner ∈ centralizer (Fin D.n) D.weight L
  dualInner_mem : dualInner ∈ centralizer (Fin D.n) D.weight L
  primal_commutes : Commute (matrixWord F L D primalInner permutation graph coefficient)
    (matrixFrobenius F L D.n D.permutation D.graph)
  dual_commutes : Commute (matrixWord F L D dualInner permutation.symm graph coefficient)
    (matrixFrobenius F L D.n D.permutation.symm D.graph)
  primalAction : ∀ lower : Bool, MulAut (rationalGroup F L D lower)
  primal_square : ∀ (lower : Bool) (g : rationalGroup F L D lower),
    (primalAction lower g).val = matrixWord F L D primalInner permutation graph coefficient g.val
  dualAction : ∀ lower : Bool, MulAut (rationalDual F L D lower)
  dual_square : ∀ (lower : Bool) (g : rationalDual F L D lower) (x : MatrixGL L D.n),
    ProjGenLinGroup.mk x=g.val →
      (dualAction lower g).val = ProjGenLinGroup.mk
        (matrixWord F L D dualInner permutation.symm graph coefficient x)

variable {F L} (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)

/-- Ruhstorfer Section2.9, actual inverse-dual series covariance.
Diagonal preservation is a later specialization, not a separate oracle. -/
def SeriesEquivarianceInput : Prop :=
  ∀ (D : BlockDatum F L) (A : PairedBlockAction F L p D) (lower : Bool)
    (s : rationalDual F L D lower),
    semisimple F L D s.val →
    ∀ chi : Irr (rationalGroup F L D lower),
      chi ∈ series p psi U D lower s ↔
        Irr.automorphism (A.primalAction lower) chi ∈
          series p psi U D lower ((A.dualAction lower).symm s)

/-- Algebraic projective block normalization, tested on all coefficient
algebras via an actual matrix lift. No finite-normalizer substitution. -/
def algebraicallyNormalizesDual (D : BlockDatum F L)
    (x : rationalDual F L D false) : Prop :=
  ∃ g : MatrixGL L D.n, ProjGenLinGroup.mk g=x.val ∧
    ∀ (A : Type) [CommRing A] [Algebra L A] (y : GeneralLinearGroup (Fin D.n) A),
      y ∈ centralizer (Fin D.n) D.weight A ↔
        GeneralLinearGroup.map (algebraMap L A) g * y *
          (GeneralLinearGroup.map (algebraMap L A) g)⁻¹ ∈
            centralizer (Fin D.n) D.weight A

/-- The concrete type-A relative normalizer ANTI-correspondence. Its
two matrix representatives induce inverse permutations of the same
equal-weight blocks. Within-block factors and common scalars are allowed. -/
def relativeCorrespondence (D : BlockDatum F L)
    (g : rationalGroup F L D false) (x : rationalDual F L D false) : Prop :=
  ∃ w : Equiv.Perm (Fin D.n),
    (∀ i j, D.weight (w i)=D.weight (w j) ↔ D.weight i=D.weight j) ∧
    ∃ l lstar : MatrixGL L D.n,
      l ∈ centralizer (Fin D.n) D.weight L ∧
      lstar ∈ centralizer (Fin D.n) D.weight L ∧
      g.val = l * permutationUnit L w ∧
      x.val = ProjGenLinGroup.mk (lstar * permutationUnit L w.symm)

/-- Universal surjectivity corollary of the rational relative-Weyl
ANTI-isomorphism. Actual rational primal representatives, literal
algebraic normalization and the inverse-block coordinate relation remain
visible. There is no selected source s, character or correction target. -/
def RelativeNormalizerLiftInput : Prop :=
  ∀ (D : BlockDatum F L) (x : rationalDual F L D false),
    algebraicallyNormalizesDual (F:=F) (L:=L) D x →
    ∃ g : rationalGroup F L D false,
      algebraicallyNormalizes (F:=F) (L:=L) D g ∧
        relativeCorrespondence (F:=F) (L:=L) D g x

/-- The converse universal lift from the SAME rational relative-Weyl
ANTI-isomorphism. This is needed for arbitrary rational primal normalizers,
not only for chosen corrections coming from the dual side. It supplies no
character fixedness or desired normalizer equality. -/
def PrimalRelativeNormalizerLiftInput : Prop :=
  ∀ (D : BlockDatum F L) (g : rationalGroup F L D false),
    algebraicallyNormalizes (F:=F) (L:=L) D g →
    ∃ x : rationalDual F L D false,
      algebraicallyNormalizesDual (F:=F) (L:=L) D x ∧
        relativeCorrespondence (F:=F) (L:=L) D g x

end Feit.ClassicalBlockDLEquivarianceInterfaceR7

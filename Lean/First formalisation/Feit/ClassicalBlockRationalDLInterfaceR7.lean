import Feit.LangFixedTransporterR3
import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.FiniteClassicalLangStatementR6
import Feit.ProjectiveDiagonalCentralizerR6
import Feit.SourceFiniteFieldConventionR5
import Feit.IrrGaloisActions

/-!
UNAPPROVED REVISED V2 DRAFT. Not installed, not typechecked, no use.
V1 is preserved with its two independently detected interface errors.

Concrete normal form for the OLD rational DL statements, GM 2.5.24,
2.6.1--2, 3.3.14, 3.3.22 and Ruhstorfer 2022 Section 2.10.
The source interpretation is pinned separately in
rational-dl-series-concrete-contract-design-v2.json. No source-map inhabitant,
DL theorem, chosen beta or Feit conclusion is asserted here.

The primal algebraic group is SL_n, the dual is PGL_n. Both are the actual
matrix models over the SAME algebraic closure, with the indicated monomial
q-Frobenius (optionally inverse transpose). Their block Levi models are
respectively the determinant-one equal-weight centralizer and the image
of the full block MatrixGL centralizer modulo the COMMON scalar torus.
The duality uses the standard type-A root datum: X(SL)=Y(PGL) is
Z^n / Z*(1,...,1), while Y(SL)=X(PGL) is the sum-zero lattice, with the
literal coordinate pairing. If primal coordinates use e, dual coordinates
use e.symm. Writing (P_e a)_i=a_(e.symm i), primal Frobenius pulls characters
back by epsilon*q*P_e.transpose = epsilon*q*P_(e.symm), and the indicated
dual Frobenius pushes cocharacters forward by precisely the same map.
TorusPair similarly uses v on the primal side and v.symm on the dual side.
This is GM Definition1.5.17(b), 1.5.18 and 1.6.19-20, not a free IsDual
predicate. The dual action is pinned on EVERY projective matrix by its
inverse-permutation quotient square. Both e and e.symm preserve the same
equal-weight partition; equality of the two rational fixed groups is NOT
asserted.

Actual diagonal-torus conjugators, rational points, finite characters and
the fixed psi convention are retained. A published U interpretation fixes
the toral dual-character maps, toral DL columns, ranks and induction below.
It may remain explicit under the B/C benchmark, but an arbitrary choice of
these fields has NO published interpretation and is not an approved input.

All actual source uses still owe transport of the SAME represented ambient
and block inclusions into this normal form, with compatible primal/dual
coordinates. In particular, an original source parameter fixed by the
same-e model cannot silently be used in the inverse-e dual model. Its
actual algebraic group/Levi/torus transport and parameter image remain an
explicit source-instantiation obligation; a finite point bijection is
insufficient. In GU that transport must retain the original K/F and e via
the actual quadratic tensor splitting; e is not invented by this normal form.
Finite fixed-point bijections alone do not discharge that obligation.

This first bounded draft separates the four core universal clauses.
Geometric/dual-compatible automorphism covariance and relative-Weyl
ANTI-isomorphism are NOT replaced by abstract finite automorphism axioms;
their concrete transport types are a separate pending sibling.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalBlockRationalDLInterfaceR7
open Matrix LangFixedTransporterR3 GeneralLinearWeightCentralizerR6
open ProjectiveDiagonalCentralizerR6 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

abbrev MatrixGL (n : ℕ) := GeneralLinearGroup (Fin n) L
abbrev PGL (n : ℕ) := ProjGenLinGroup (Fin n) L

/-- Literal monomial Frobenius on actual matrices. -/
def matrixFrobenius (n : ℕ) (e : Equiv.Perm (Fin n)) (b : Bool) : MulAut (MatrixGL L n) :=
  WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L e b (qFrobeniusEquiv F L)

/-- The projective action is uniquely pinned by its value on every MatrixGL lift.
No chosen rational semisimple element or centralizer assertion occurs here. -/
structure FrobeniusDatum where
  n : ℕ
  positive : 0 < n
  permutation : Equiv.Perm (Fin n)
  graph : Bool
  projective : MulAut (PGL L n)
  projective_square : ∀ g : MatrixGL L n,
    projective (ProjGenLinGroup.mk g) =
      ProjGenLinGroup.mk (matrixFrobenius F L n permutation.symm graph g)

def primal (D : FrobeniusDatum F L) : Subgroup (MatrixGL L D.n) :=
  (GeneralLinearGroup.det.ker) ⊓
    fixedSubgroup (matrixFrobenius F L D.n D.permutation D.graph)

def dual (D : FrobeniusDatum F L) : Subgroup (PGL L D.n) :=
  fixedSubgroup D.projective

/-- Ordered block data. Stability is a literal equality of weight fibers;
finiteness concerns these independently defined actual rational groups. -/
structure BlockDatum extends FrobeniusDatum F L where
  weight : Fin n → ℤ
  fibers : ∀ i j, weight (permutation i) = weight (permutation j) ↔ weight i = weight j
  finite_primal : Finite (primal F L toFrobeniusDatum)
  finite_dual : Finite (dual F L toFrobeniusDatum)

attribute [instance] BlockDatum.finite_primal BlockDatum.finite_dual

def primalLevi (D : BlockDatum F L) : Subgroup (primal F L D.toFrobeniusDatum) :=
  (centralizer (Fin D.n) D.weight L).comap (primal F L D.toFrobeniusDatum).subtype

def dualLevi (D : BlockDatum F L) : Subgroup (dual F L D.toFrobeniusDatum) :=
  ((centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk).comap
    (dual F L D.toFrobeniusDatum).subtype

/-- The actual group at either end, realized as a subgroup of MatrixGL. -/
def rationalGroup (D : BlockDatum F L) (lower : Bool) : Subgroup (MatrixGL L D.n) :=
  if lower then primal F L D.toFrobeniusDatum ⊓ centralizer (Fin D.n) D.weight L
  else primal F L D.toFrobeniusDatum

def rationalDual (D : BlockDatum F L) (lower : Bool) : Subgroup (PGL L D.n) :=
  if lower then dual F L D.toFrobeniusDatum ⊓
    (centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk
  else dual F L D.toFrobeniusDatum

instance rationalGroup_finite (D : BlockDatum F L) (lower : Bool) :
    Finite (rationalGroup F L D lower) := by
  cases lower
  · change Finite (primal F L D.toFrobeniusDatum)
    infer_instance
  · exact Finite.of_injective (fun x : rationalGroup F L D true =>
      (⟨x.val,x.property.1⟩ : primal F L D.toFrobeniusDatum))
        (fun _ _ h => Subtype.ext (congrArg (fun z : primal F L D.toFrobeniusDatum => z.val) h))

instance rationalDual_finite (D : BlockDatum F L) (lower : Bool) :
    Finite (rationalDual F L D lower) := by
  cases lower
  · change Finite (dual F L D.toFrobeniusDatum)
    infer_instance
  · exact Finite.of_injective (fun x : rationalDual F L D true =>
      (⟨x.val,x.property.1⟩ : dual F L D.toFrobeniusDatum))
        (fun _ _ h => Subtype.ext (congrArg (fun z : dual F L D.toFrobeniusDatum => z.val) h))

/-- Distinct integer weights give the literal diagonal MatrixGL torus. -/
def diagonalTorus (n : ℕ) : Subgroup (MatrixGL L n) :=
  centralizer (Fin n) (fun i => (i.val : ℤ)) L

def torusConjugate (n : ℕ) (k : MatrixGL L n) : Subgroup (MatrixGL L n) :=
  (diagonalTorus L n).map (MulAut.conj k).toMonoidHom

def diagonalFrobenius (n : ℕ) (v : Equiv.Perm (Fin n)) (b : Bool)
    (u : Fin n → Lˣ) : Fin n → Lˣ := fun i =>
  let a := Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv (u (v.symm i))
  if b then a⁻¹ else a

/-- Actual paired maximal-torus coordinates. Primal v and dual v.symm
encode the transpose compatibility of the literal root-data map. The
ambient dual Frobenius likewise uses D.permutation.symm. Lower pairs have
both conjugators in the literal geometric block Levi. -/
structure TorusPair (D : BlockDatum F L) (lower : Bool) where
  primalConjugator : MatrixGL L D.n
  dualConjugator : MatrixGL L D.n
  permutation : Equiv.Perm (Fin D.n)
  primal_equation : ∀ u : Fin D.n → Lˣ,
    matrixFrobenius F L D.n D.permutation D.graph
      (primalConjugator * diagonalUnit L (Fin D.n) u * primalConjugator⁻¹) =
      primalConjugator * diagonalUnit L (Fin D.n)
        (diagonalFrobenius F L D.n permutation D.graph u) * primalConjugator⁻¹
  dual_equation : ∀ u : Fin D.n → Lˣ,
    matrixFrobenius F L D.n D.permutation.symm D.graph
      (dualConjugator * diagonalUnit L (Fin D.n) u * dualConjugator⁻¹) =
      dualConjugator * diagonalUnit L (Fin D.n)
        (diagonalFrobenius F L D.n permutation.symm D.graph u) * dualConjugator⁻¹
  lower_primal : lower = true → primalConjugator ∈ centralizer (Fin D.n) D.weight L
  lower_dual : lower = true → dualConjugator ∈ centralizer (Fin D.n) D.weight L

def torusPoints (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower) :
    Subgroup (rationalGroup F L D lower) :=
  (torusConjugate L D.n T.primalConjugator).comap (rationalGroup F L D lower).subtype

def dualTorusPoints (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower) :
    Subgroup (rationalDual F L D lower) :=
  ((torusConjugate L D.n T.dualConjugator).map ProjGenLinGroup.mk).comap
    (rationalDual F L D lower).subtype

/-- Concrete semisimplicity in the actual algebraically closed projective model. -/
def semisimple (D : BlockDatum F L) (s : PGL L D.n) : Prop :=
  ∃ k : MatrixGL L D.n, ∃ u : Fin D.n → Lˣ,
    s = ProjGenLinGroup.mk (k * diagonalUnit L (Fin D.n) u * k⁻¹)

/-- FULL rational dual centralizer, not only its identity component. -/
def fullCentralizerContained (D : BlockDatum F L)
    (s : rationalDual F L D true) : Prop :=
  ∀ x : rationalDual F L D false, Commute x.val s.val →
    x.val ∈ (centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk

/-- Strong geometric hypothesis for the normalizer clause ONLY: every
point of the FULL projective centralizer over the algebraic closure lies
in the literal projective block group. In the classical algebraic-group
interpretation this implies C^0(s) <= L* as required in Ruhstorfer 2.10.
This is not inferred from containment of finite rational points. No
nonreduced centralizer functor is identified by this definition. -/
def fullAlgebraicCentralizerContained (D : BlockDatum F L)
    (s : rationalDual F L D true) : Prop :=
  ∀ x : PGL L D.n, Commute x s.val →
    x ∈ (centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk

/-- Fixed published source data, universal in concrete block data. The toral
duality is fixed by psi and the displayed coordinate pairing. The ranks
are the actual F-split ranks of these algebraic groups, NEVER beta-dependent.
Induction on all functions denotes its canonical class-average extension;
all theorem clauses below apply to actual irreducible trace functions. -/
structure PublishedSource (p : ℕ)
    (psi : SourceFiniteFieldConventionR5.Convention L p) where
  dualCharacter : ∀ (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower),
    dualTorusPoints F L D lower T → (torusPoints F L D lower T →* ℂˣ)
  toralColumn : ∀ (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower),
    (torusPoints F L D lower T →* ℂˣ) → (rationalGroup F L D lower → cyclotomicClosure)
  induction : ∀ D : BlockDatum F L,
    (rationalGroup F L D true → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (rationalGroup F L D false → cyclotomicClosure)
  splitRank : ∀ (D : BlockDatum F L) (lower : Bool), ℕ

variable {F L} (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)

/-- GM Definition 2.6.1: the series is DERIVED from actual toral columns. -/
def series (D : BlockDatum F L) (lower : Bool) (s : rationalDual F L D lower) :
    Set (Irr (rationalGroup F L D lower)) := {chi |
  ∃ T : TorusPair F L D lower, ∃ hs : s ∈ dualTorusPoints F L D lower T,
    characterInnerProduct
      (fun g => (U.toralColumn D lower T (U.dualCharacter D lower T ⟨s,hs⟩) g : ℂ))
      (fun g => chi g) ≠ 0}

def sign (D : BlockDatum F L) : cyclotomicClosure :=
  (-1) ^ (U.splitRank D true + U.splitRank D false)

def lowerToUpperDual (D : BlockDatum F L) (s : rationalDual F L D true) :
    rationalDual F L D false := ⟨s.val,s.property.1⟩

/-- GM 2.5.24/2.6.2, explicitly universal in actual semisimple parameters. -/
def RationalSeriesPartitionInput : Prop :=
  ∀ (D : BlockDatum F L) (lower : Bool),
    (∀ chi : Irr (rationalGroup F L D lower), ∃ s : rationalDual F L D lower,
      semisimple F L D s.val ∧ chi ∈ series p psi U D lower s) ∧
    (∀ s t : rationalDual F L D lower,
      semisimple F L D s.val → semisimple F L D t.val →
      ((∃ chi, chi ∈ series p psi U D lower s ∧ chi ∈ series p psi U D lower t) ↔
        ∃ x : rationalDual F L D lower, x*s*x⁻¹=t))

/-- GM 3.3.22. Fixed global sign, both directions and UNIQUE beta; all upper
characters quantified. No chosen source chi or desired beta is a field. -/
def SignedSeriesBijectionInput : Prop :=
  ∀ (D : BlockDatum F L) (s : rationalDual F L D true),
    semisimple F L D s.val → fullCentralizerContained F L D s →
    (∀ beta : Irr (rationalGroup F L D true), beta ∈ series p psi U D true s →
      ∃ chi : Irr (rationalGroup F L D false),
        chi ∈ series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s) ∧
        ∀ g, chi g = (sign p psi U D * U.induction D beta.closureValue g : ℂ)) ∧
    (∀ chi : Irr (rationalGroup F L D false),
      chi ∈ series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s) →
      ∃! beta : Irr (rationalGroup F L D true),
        beta ∈ series p psi U D true s ∧
        ∀ g, chi g = (sign p psi U D * U.induction D beta.closureValue g : ℂ))

/-- GM Corollary 3.3.14. SAME R; no assumption that sigma fixes s's series. -/
def DLGaloisCommutationInput : Prop :=
  ∀ (D : BlockDatum F L) (beta : Irr (rationalGroup F L D true))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : rationalGroup F L D false),
      U.induction D (fun m => sigma (beta.closureValue m)) g =
        sigma (U.induction D beta.closureValue g)

/-- The actual algebraic block inclusion is normalized over EVERY L-algebra;
this is stronger data than normalization of its finite rational point group. -/
def algebraicallyNormalizes (D : BlockDatum F L) (g : rationalGroup F L D false) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra L A] (x : GeneralLinearGroup (Fin D.n) A),
    x ∈ centralizer (Fin D.n) D.weight A ↔
      GeneralLinearGroup.map (algebraMap L A) g.val * x *
        (GeneralLinearGroup.map (algebraMap L A) g.val)⁻¹ ∈
          centralizer (Fin D.n) D.weight A

/-- Ruhstorfer 2.10, ordinary-series specialization with ell away from all
relevant finite orders. BOTH the rational full-centralizer condition and a
strong sufficient algebraic full-centralizer condition are explicit. The
latter discharges the independent C^0(s) <= L* hypothesis of that source.
The restriction is pinned by the literal ambient conjugation square.
No arbitrary automorphism/normalizer relation is supplied. -/
def OrdinarySeriesNormalizerInput : Prop :=
  ∀ (D : BlockDatum F L) (s : rationalDual F L D true),
    semisimple F L D s.val → fullCentralizerContained F L D s →
    fullAlgebraicCentralizerContained F L D s →
    ∀ (g : rationalGroup F L D false)
      (a : MulAut (rationalGroup F L D true)),
      (∀ m, (a m).val = g.val*m.val*g.val⁻¹) → algebraicallyNormalizes (F:=F) (L:=L) D g →
      ((∀ beta : Irr (rationalGroup F L D true),
          beta ∈ series p psi U D true s ↔
            Irr.automorphism a beta ∈ series p psi U D true s) ↔
        g.val ∈ centralizer (Fin D.n) D.weight L)

end Feit.ClassicalBlockRationalDLInterfaceR7

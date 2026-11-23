import Feit.ClassicalBlockRationalDLInterfaceR7
import Feit.ClassicalToralDualityEvaluationInterfaceR7
import Feit.TypeATorusForwardConjugationR8
import Feit.TypeAProductTorusR8
import Feit.TypeAProjectiveDualWordR9
import Feit.ClassicalConcreteTorusBaseChangeR8

/-! UNAPPROVED PROPOSAL: bounded definition-only typing of a concrete paired
cyclic-product domain. No published input is approved, no inhabitant is
constructed and no consumer is authorized. The actual original reference,
geometric root-data recognition, full stable-torus/parameter coverage and
Taylor applicability remain separate obligations. The paired reference and
all coefficient-algebra equations are literal structural data. Pending root
lemmas are not invoked. This module is not Stage C.
-/
noncomputable section
open scoped Classical BigOperators
open Matrix
namespace Feit.PairedCyclicProductToralDomainR9
open ProjectiveDiagonalCentralizerR6

variable (L : Type) [Field L] [IsAlgClosed L]
variable (p : ℕ) [Fact p.Prime] [CharP L p]

abbrev Index (r : ℕ) := Fin (r+1)
abbrev MatrixGL (n : ℕ) := GeneralLinearGroup (Fin n) L
abbrev PGL (n : ℕ) := ProjGenLinGroup (Fin n) L

def next (r : ℕ) : Equiv.Perm (Index r) :=
  TypeAProjectiveDualWordR9.successor r

structure MatrixData (r n : ℕ) where
  positive_size : 0<n
  permutation : Index r → Equiv.Perm (Fin n)
  graph : Index r → Bool
  step : Index r → ℕ
  positive_step : ∀j, 0<step j
  primalInner : Index r → MatrixGL L n
  dualInner : Index r → MatrixGL L n
  weight : Fin n → ℤ

def baseChange {n : ℕ} (A : Type) [CommRing A] [Algebra L A]
    (C : MatrixGL L n) : GeneralLinearGroup (Fin n) A :=
  GeneralLinearGroup.map (algebraMap L A) C

/-- Primal target j receives the literal arrow at predecessor(j). -/
def primalPolynomial {r n : ℕ} (D : MatrixData L r n)
    (A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A) :
    Index r → GeneralLinearGroup (Fin n) A := fun j =>
  let i := (next r).symm j
  let C := baseChange L A (D.primalInner i)
  C * TypeATorusForwardConjugationR8.matrixWord L (Fin n) p
    (D.step i) (D.graph i) (D.permutation i) A (g i) * C⁻¹

/-- Dual target j receives source next(j); its local permutation is inverse. -/
def dualPolynomial {r n : ℕ} (D : MatrixData L r n)
    (A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A) :
    Index r → GeneralLinearGroup (Fin n) A := fun j =>
  let C := baseChange L A (D.dualInner j)
  C * TypeATorusForwardConjugationR8.matrixWord L (Fin n) p
    (D.step j) (D.graph j) (D.permutation j).symm A (g (next r j)) * C⁻¹

def productSubgroup {J G : Type} [Group G] (H : J → Subgroup G) :
    Subgroup (J → G) where
  carrier g := ∀j, g j ∈ H j
  one_mem' j := (H j).one_mem
  mul_mem' := by intro a b ha hb j; exact (H j).mul_mem (ha j) (hb j)
  inv_mem' := by intro a ha j; exact (H j).inv_mem (ha j)

def geometricLevi {r n : ℕ} (D : MatrixData L r n) :
    Subgroup (Index r → MatrixGL L n) :=
  productSubgroup (fun _ => GeneralLinearWeightCentralizerR6.centralizer
    (Fin n) D.weight L)

def geometricDualLevi {r n : ℕ} (D : MatrixData L r n) :
    Subgroup (Index r → PGL L n) :=
  productSubgroup (fun _ => (GeneralLinearWeightCentralizerR6.centralizer
    (Fin n) D.weight L).map ProjGenLinGroup.mk)

/-- Literal polynomial conditions, rather than a free Steinberg predicate. -/
structure WordDatum (r n : ℕ) extends MatrixData L r n where
  primal : MulAut (Index r → MatrixGL L n)
  dual : MulAut (Index r → PGL L n)
  primal_square : ∀g, primal g = primalPolynomial L p toMatrixData L g
  dual_square : ∀g : Index r → MatrixGL L n,
    dual (fun j => ProjGenLinGroup.mk (g j)) =
      fun j => ProjGenLinGroup.mk (dualPolynomial L p toMatrixData L g j)
  primal_levi : ∀(A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A),
    (∀j, g j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) weight A) →
    ∀j, primalPolynomial L p toMatrixData A g j ∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin n) weight A
  dual_levi : ∀(A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A),
    (∀j, g j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) weight A) →
    ∀j, dualPolynomial L p toMatrixData A g j ∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin n) weight A
  primal_positive_power : ∃m t : ℕ, 0<m ∧ 0<t ∧
    ∀(A : Type) [CommRing A] [Algebra L A]
      (g : Index r → GeneralLinearGroup (Fin n) A),
      (primalPolynomial L p toMatrixData A)^[m] g =
        fun j => GeneralLinearGroup.map
          (SpecialLinearPolynomialActionsR8.scalarPower L p t A) (g j)
  dual_positive_power : ∃m t : ℕ, 0<m ∧ 0<t ∧
    ∀(A : Type) [CommRing A] [Algebra L A]
      (g : Index r → GeneralLinearGroup (Fin n) A),
      (dualPolynomial L p toMatrixData A)^[m] g =
        fun j => GeneralLinearGroup.map
          (SpecialLinearPolynomialActionsR8.scalarPower L p t A) (g j)
  finite_primal : Finite (LangFixedTransporterR3.fixedSubgroup primal)
  finite_dual : Finite (LangFixedTransporterR3.fixedSubgroup dual)

attribute [instance] WordDatum.finite_primal WordDatum.finite_dual

def rationalGroup {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) :
    Subgroup (Index r → MatrixGL L n) :=
  LangFixedTransporterR3.fixedSubgroup D.primal ⊓
    (productSubgroup (fun _ : Index r =>
      (GeneralLinearGroup.det : MatrixGL L n →* Lˣ).ker) ⊓
      if lower then geometricLevi L D.toMatrixData else ⊤)

def rationalDual {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) :
    Subgroup (Index r → PGL L n) :=
  LangFixedTransporterR3.fixedSubgroup D.dual ⊓
    if lower then geometricDualLevi L D.toMatrixData else ⊤

instance rationalGroup_finite {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) :
    Finite (rationalGroup L p D lower) :=
  Finite.of_injective
    (fun x : rationalGroup L p D lower =>
      (⟨x.val,x.property.1⟩ : LangFixedTransporterR3.fixedSubgroup D.primal))
    (by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun z : LangFixedTransporterR3.fixedSubgroup D.primal => z.val) h)

instance rationalDual_finite {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) :
    Finite (rationalDual L p D lower) :=
  Finite.of_injective
    (fun x : rationalDual L p D lower =>
      (⟨x.val,x.property.1⟩ : LangFixedTransporterR3.fixedSubgroup D.dual))
    (by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun z : LangFixedTransporterR3.fixedSubgroup D.dual => z.val) h)

def unitPower (A : Type) [CommRing A] [Algebra L A]
    (k : ℕ) (b : Bool) (u : Aˣ) : Aˣ :=
  let v := Units.map (SpecialLinearPolynomialActionsR8.scalarPower L p k A).toMonoidHom u
  if b then v⁻¹ else v

def conjugateDiagonal {r n : ℕ} (A : Type) [CommRing A] [Algebra L A]
    (C : Index r → MatrixGL L n) (u : Index r → Fin n → Aˣ) :
    Index r → GeneralLinearGroup (Fin n) A := fun j =>
  baseChange L A (C j) * ClassicalConcreteTorusBaseChangeR8.diagonalUnit A (Fin n) (u j) *
    (baseChange L A (C j))⁻¹

/-- Actual paired product tori; the equations hold on ALL coefficient algebras. -/
structure TorusPair {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) where
  primalConjugator : Index r → MatrixGL L n
  dualConjugator : Index r → MatrixGL L n
  permutation : Index r → Equiv.Perm (Fin n)
  primal_equation : ∀(A : Type) [CommRing A] [Algebra L A]
    (u : Index r → Fin n → Aˣ),
    primalPolynomial L p D.toMatrixData A (conjugateDiagonal L A primalConjugator u) =
      conjugateDiagonal L A primalConjugator (fun j i =>
        let h := (next r).symm j
        unitPower L p A (D.step h) (D.graph h) (u h ((permutation h).symm i)))
  dual_equation : ∀(A : Type) [CommRing A] [Algebra L A]
    (u : Index r → Fin n → Aˣ),
    dualPolynomial L p D.toMatrixData A (conjugateDiagonal L A dualConjugator u) =
      conjugateDiagonal L A dualConjugator (fun j i =>
        unitPower L p A (D.step j) (D.graph j) (u (next r j) (permutation j i)))
  lower_primal : lower=true → ∀j, primalConjugator j ∈
    GeneralLinearWeightCentralizerR6.centralizer (Fin n) D.weight L
  lower_dual : lower=true → ∀j, dualConjugator j ∈
    GeneralLinearWeightCentralizerR6.centralizer (Fin n) D.weight L

/-- A concrete reference in the SAME lower Levi, plus the exact condition
that its common local permutation preserves the equal-weight root subset.
No field asserts duality, source applicability or a character conclusion. -/
structure PairedWordDatum (r n : ℕ) where
  raw : WordDatum L p r n
  reference : TorusPair L p raw true
  reference_block_iff : ∀j i h,
    raw.weight (reference.permutation j i)=raw.weight (reference.permutation j h) ↔
      raw.weight i=raw.weight h

def signedStep {r n : ℕ} (D : PairedWordDatum L p r n) (j : Index r) : ℤ :=
  if D.raw.graph j then -((p:ℤ)^D.raw.step j) else (p:ℤ)^D.raw.step j

def rootWeight {r n : ℕ} (D : PairedWordDatum L p r n) (lower : Bool) : Fin n→ℤ :=
  if lower then D.raw.weight else fun _=>0

/-- These are the actual native integral root data, one scalar quotient per
factor. The dual is literally the flip; its lower subset uses SAME weights. -/
def referencePrimalDatum {r n : ℕ} (D : PairedWordDatum L p r n) (lower : Bool) :=
  TypeAProductRootDatumR8.specialDatum (Index r) (Fin n)
    ⟨0,D.raw.positive_size⟩ (rootWeight L p D lower)

def referenceDualDatum {r n : ℕ} (D : PairedWordDatum L p r n) (lower : Bool) :=
  TypeAProductRootDatumR8.projectiveDatum (Index r) (Fin n)
    ⟨0,D.raw.positive_size⟩ (rootWeight L p D lower)

def referencePrimalPullback {r n : ℕ} (D : PairedWordDatum L p r n) :=
  TypeAProductTorusR8.primalPullback (Index r) (Fin n) (next r)
    D.reference.permutation (signedStep L p D)

def referenceDualPullback {r n : ℕ} (D : PairedWordDatum L p r n) :=
  TypeAProductTorusR8.oppositePullback (Index r) (Fin n) (next r)
    D.reference.permutation (signedStep L p D)

theorem reference_adjoint {r n : ℕ} (D : PairedWordDatum L p r n)
    (x : Index r→TypeADiagonalLatticesR8.Character (Fin n))
    (y : Index r→TypeADiagonalLatticesR8.Cocharacter (Fin n)) :
    TypeAProductRootDatumR8.productPairing (Index r) (Fin n)
      (referencePrimalPullback L p D x) y =
    TypeAProductRootDatumR8.productPairing (Index r) (Fin n)
      x (referenceDualPullback L p D y) :=
  TypeAProductTorusR8.opposite_adjoint (Index r) (Fin n) (next r)
    D.reference.permutation (signedStep L p D) x y

/- Required native/source recognition before use (not extra data fields):
For a root at (h,a,b), referencePrimalPullback sends it to p^step(prev h)
times the root at (prev h,v_(prev h)^-1(a),v_(prev h)^-1(b)), swapping the
two labels when graph(prev h) holds. referenceDualPullback sends the coroot
at (h,a,b) to p^step(h) times the coroot at (next h,v_h(a),v_h(b)), with the
graph(h) swap. The two root permutations are inverse. Their restrictions to
the SAME equal-weight subset commute with inclusion into the full roots.
ROOT is proving these literal native squares in TypeAProductRootFrobeniusR9.
No pending lemma is invoked here.

D.reference.primal_equation and dual_equation over EVERY coefficient
algebra identify these maps with the actual two inner-corrected morphisms
on the paired reference tori. Both reference conjugators belong to the
SAME weight centralizers. Those facts, the actual native SL/PGL root data,
and the explicit root/coroot squares supply the proposed source duality
recognition; bare lattice adjointness alone does not. The positive-power
guards separately establish the Steinberg condition. No existence of a
reference is asserted for arbitrary raw data or for the original source.
-/

def torusPoints {r n : ℕ} (D : WordDatum L p r n) (lower : Bool)
    (T : TorusPair L p D lower) : Subgroup (rationalGroup L p D lower) :=
  (productSubgroup (fun j => ClassicalBlockRationalDLInterfaceR7.torusConjugate
    L n (T.primalConjugator j))).comap (rationalGroup L p D lower).subtype

def dualTorusPoints {r n : ℕ} (D : WordDatum L p r n) (lower : Bool)
    (T : TorusPair L p D lower) : Subgroup (rationalDual L p D lower) :=
  (productSubgroup (fun j => (ClassicalBlockRationalDLInterfaceR7.torusConjugate
    L n (T.dualConjugator j)).map ProjGenLinGroup.mk)).comap
      (rationalDual L p D lower).subtype

def semisimple {r n : ℕ} (s : Index r → PGL L n) : Prop :=
  ∀j, ∃C : MatrixGL L n, ∃u : Fin n → Lˣ,
    s j = ProjGenLinGroup.mk (C*diagonalUnit L (Fin n) u*C⁻¹)

variable (F : Type) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L]
/-- Concrete first-coordinate identifications, not character/series hypotheses. -/
structure ReturnIdentification (r : ℕ)
    (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
    (D : WordDatum L p r D0.n) where
  weight_eq : D.weight=D0.weight
  primal_return : ∀g : Index r → MatrixGL L D0.n,
    ((D.primal^(r+1)) g) 0 = ClassicalBlockRationalDLInterfaceR7.matrixFrobenius
      F L D0.n D0.permutation D0.graph (g 0)
  dual_return : ∀g : Index r → PGL L D0.n, ((D.dual^(r+1)) g) 0=D0.projective (g 0)
  primalEquiv : ∀lower : Bool, rationalGroup L p D lower ≃*
    ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower
  dualEquiv : ∀lower : Bool, rationalDual L p D lower ≃*
    ClassicalBlockRationalDLInterfaceR7.rationalDual F L D0 lower
  primal_coordinate : ∀lower g, (primalEquiv lower g).val=g.val 0
  dual_coordinate : ∀lower g, (dualEquiv lower g).val=g.val 0

/-- Concrete one-factor adapter data. Every map is pinned by coordinate
zero and the SAME old conjugators. Existence must be constructed separately;
these fields contain no dual-character, column or series equality. -/
structure LengthOneIdentification
    (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
    (D : PairedWordDatum L p 0 D0.n) (k : ℕ) where
  cardinality : Nat.card F=p^k
  bare_permutation : ∀j, D.raw.permutation j=D0.permutation
  graph : ∀j, D.raw.graph j=D0.graph
  step : ∀j, D.raw.step j=k
  primal_inner : ∀j, D.raw.primalInner j=1
  dual_inner : ∀j, D.raw.dualInner j=1
  returnData : ReturnIdentification L p F 0 D0 D.raw
  torus : ∀lower (T0 : ClassicalBlockRationalDLInterfaceR7.TorusPair F L D0 lower),
    TorusPair L p D.raw lower
  torus_primal : ∀lower T0 j, (torus lower T0).primalConjugator j=T0.primalConjugator
  torus_dual : ∀lower T0 j, (torus lower T0).dualConjugator j=T0.dualConjugator
  torus_permutation : ∀lower T0 j, (torus lower T0).permutation j=T0.permutation
  primalTorusEquiv : ∀lower T0,
    torusPoints L p D.raw lower (torus lower T0) ≃*
      ClassicalBlockRationalDLInterfaceR7.torusPoints F L D0 lower T0
  dualTorusEquiv : ∀lower T0,
    dualTorusPoints L p D.raw lower (torus lower T0) ≃*
      ClassicalBlockRationalDLInterfaceR7.dualTorusPoints F L D0 lower T0
  primal_torus_coordinate : ∀lower T0 t,
    (primalTorusEquiv lower T0 t).val=returnData.primalEquiv lower t.val
  dual_torus_coordinate : ∀lower T0 t,
    (dualTorusEquiv lower T0 t).val=returnData.dualEquiv lower t.val

end Feit.PairedCyclicProductToralDomainR9

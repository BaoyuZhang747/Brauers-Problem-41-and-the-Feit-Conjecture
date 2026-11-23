import Feit.TypeAProductSpecialPointsCoreR10
import Feit.E8A4OriginalLatticeCoordinatesR50
import Feit.ConnectedCentralizerFiniteModelStatementR56
import Feit.ImportedAlgebraicGeometryMorphismsFiniteR12

/-! DEFINITION-ONLY WORK: no source inhabitant, registration or application.

This is a projection at a FIXED original algebraic E8 model and its actual
A4+A4 centralizer root datum. The source applicability must identify the
given maximal torus and its algebraic characters with L, the roots/coroots
with the original subsystem, and the lattice map with the literal inclusion
L -> WeightPair (root exponents one). An abstract point-group equivalence
does not provide that identification. No arbitrary admissibility predicate
or desired group morphism is a field of Target.

GM 1.3.12 supplies the central isogeny for these actual root data; GM 1.5.9
supplies the compatible lifted Steinberg map. Conrad's scheme-level central
isogeny/kernel clause is a SEPARATE precise-source gate for the all-algebra
annihilator assertion below. No K-point-to-scheme inference is made.
The cokernel has order five only after the retained original self-dual
lattice theorem is applied; no slope or annihilator relation is assumed.

The SAME H/i/t and torus are fixed in Target. Their actual E8/root-datum
interpretation remains an original application obligation. This definition
is not a theorem for arbitrary values of Target. It has no inhabitant here.
There is no finite-point surjectivity, primal Carter identification, Jordan
label, HC occurrence, field or matched-pair conclusion. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8A4PairCentralIsogenyStatementR57
open AlgebraicSchemeActionR8 TypeADiagonalLatticesR8
open TypeA4PairGlueLatticeR20 ConnectedCentralizerFiniteModelStatementR56

variable (K : Type) [Field K]
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits

/-- Literal SL5, not the unipotent strict-triangular kernel. -/
abbrev specialFive : Grp (Over (Spec (CommRingCat.of K))) :=
  SpecialLinearCentralizerSchemeR6.specialGroup K (Fin 5) (fun _ => 0)

/-- The actual categorical product of the two simply connected factors. -/
abbrev specialPair : Grp (Over (Spec (CommRingCat.of K))) :=
  ∏ᶜ (fun _ : Fin 2 => specialFive K)

/-- Literal determinant-one matrix on each affine test algebra. -/
def matrixPoint (A : CommAlgCat K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialPair K).X)
    (j : Fin 2) : Matrix.SpecialLinearGroup (Fin 5) A :=
  SpecialLinearAmbientSchemeR6.ambientPointEquiv K (Fin 5) A
    (x ≫ (Pi.π (fun _ : Fin 2 => specialFive K) j).hom.hom)

abbrev DiagonalPair (A : CommAlgCat K) :=
  Fin 2 → DiagonalSL (Fin 5) Aˣ

/-- The existing monomials on the two weight-lattice factors. -/
def pairEvaluation (A : CommAlgCat K) (d : DiagonalPair K A) :
    WeightPair →+ Additive Aˣ :=
  ((evaluate (Fin 5) Aˣ (d 0)).comp (AddMonoidHom.fst _ _)) +
    ((evaluate (Fin 5) Aˣ (d 1)).comp (AddMonoidHom.snd _ _))

def IsDiagonalPoint (A : CommAlgCat K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialPair K).X)
    (d : DiagonalPair K A) : Prop :=
  ∀ j : Fin 2, (matrixPoint K A x j).val =
    Matrix.diagonal (fun a => ((d j).val a : A))

/-- Algebraic torus coordinates: a natural equivalence on EVERY affine
test algebra, not only a group equivalence on K-points. -/
structure TorusCoordinates (L : AddSubgroup WeightPair)
    (D : Grp (Over (Spec (CommRingCat.of K)))) where
  evaluation : ∀ A : CommAlgCat K,
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ D.X) ≃*
      Multiplicative (L →+ Additive Aˣ)
  naturality : ∀ (A B : CommAlgCat K) (f : A ⟶ B)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ D.X) (l : L),
    ((evaluation B ((algSpec (CommRingCat.of K)).map f.op ≫ x)).toAdd l).toMul =
      Units.map f.hom.toMonoidHom (((evaluation A x).toAdd l).toMul)

/-- Fixed original carriers. In particular H is the GIVEN full centralizer
of t in the GIVEN ambient E8 model. Root-datum applicability is not inferred
from this structural carrier or from the pointwise centralizer statement. -/
structure Target (L : AddSubgroup WeightPair) where
  ambient : Grp (Over (Spec (CommRingCat.of K)))
  t : base K ⟶ ambient.X
  H : Grp (Over (Spec (CommRingCat.of K)))
  inclusion : H ⟶ ambient
  closed : IsClosedImmersion inclusion.hom.hom.left
  centralizer : IsCentralizer K ambient H t inclusion
  D : Grp (Over (Spec (CommRingCat.of K)))
  torusInclusion : D ⟶ H
  torusClosed : IsClosedImmersion torusInclusion.hom.hom.left
  coordinates : TorusCoordinates K L D

def TorusSquare (L : AddSubgroup WeightPair) (M : Target K L)
    (q : specialPair K ⟶ M.H) : Prop :=
  ∀ (A : CommAlgCat K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialPair K).X)
    (d : DiagonalPair K A), IsDiagonalPoint K A x d →
      x ≫ q.hom.hom =
        (M.coordinates.evaluation A).symm
          (Multiplicative.ofAdd ((pairEvaluation K A d).comp L.subtype)) ≫
            M.torusInclusion.hom.hom

/-- Exact scheme-kernel functor in the standard diagonal torus. The
slope-two/three scalar formula is to be DERIVED from the original L. -/
def KernelAnnihilator (L : AddSubgroup WeightPair) (M : Target K L)
    (q : specialPair K ⟶ M.H) : Prop :=
  ∀ (A : CommAlgCat K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialPair K).X),
    x ≫ q.hom.hom = 1 ↔
      ∃ d : DiagonalPair K A, IsDiagonalPoint K A x d ∧
        ∀ l : L, pairEvaluation K A d l.val = 0

/-- Centrality on all test schemes, not just geometric points. -/
def CentralKernel (L : AddSubgroup WeightPair) (M : Target K L)
    (q : specialPair K ⟶ M.H) : Prop :=
  ∀ (V : Over (Spec (CommRingCat.of K)))
    (x y : V ⟶ (specialPair K).X),
    x ≫ q.hom.hom = 1 → Commute x y

/-- Fixed-actual-model published-source projection. The source matching
requires the actual maximal torus, complete A4-pair root datum, literal
character inclusion, root exponents one and index five. No inhabitant is
supplied. The lifted Frobenius is constructed with the SAME q and H.
Prime-to-five is used for the selected smooth/etale application; scheme
centrality itself is not deduced from that numerical condition. -/
def OriginalPairIsogenyStatement (L : AddSubgroup WeightPair)
    (M : Target K L) : Prop :=
  IsAlgClosed K → (5 : K) ≠ 0 →
  ∀ tau : End M.H, HasFiniteModel K M.H tau →
    ∃ q : specialPair K ⟶ M.H,
      IsFinite q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
      TorusSquare K L M q ∧ KernelAnnihilator K L M q ∧
      CentralKernel K L M q ∧
      ∃ tauSC : End (specialPair K),
        tauSC ≫ q = q ≫ tau ∧ HasFiniteModel K (specialPair K) tauSC

end Feit.E8A4PairCentralIsogenyStatementR57

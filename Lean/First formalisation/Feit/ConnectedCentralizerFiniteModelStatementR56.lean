import Feit.FiniteModelSteinbergR11

/-! PROPOSITION-ONLY SOURCE PROPOSAL: NOT APPROVED FOR APPLICATION.

These definitions provide neither a theorem, an axiom nor an inhabitant.
Independent precise published-source and API review is required. The earlier
registered G2 application is navigation, not authority to widen its scope.

The two universal background obligations are separated: represent the full
prime-to-characteristic centralizer as a reduced closed subgroup scheme;
then obtain a finite model for a specified connected reduced invariant
subgroup. Connectedness is NOT concluded for an arbitrary centralizer.
No E8 point, root datum, character, Lang solution or desired family result
occurs in either proposition. The original SAME-point application is separate.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConnectedCentralizerFiniteModelStatementR56
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Full scheme-theoretic centralizer, tested on every scheme over K.
This is not equality only on algebraically closed field points. -/
def IsCentralizer (K : Type) [Field K]
    (G H : Grp (Over (Spec (CommRingCat.of K))))
    (t : base K ⟶ G.X) (i : H ⟶ G) : Prop :=
  ∀ (V : Over (Spec (CommRingCat.of K))) (g : V ⟶ G.X),
    Commute g (baseMap K V ≫ t) ↔
      ∃! h : V ⟶ H.X, h ≫ i.hom.hom = g

/-- Proposed representability/reducedness clause for finite order invertible
in the coefficient field. No connectedness or rational-form conclusion. -/
def PrimeToCharacteristicCentralizerStatement : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K]
    (G : Grp (Over (Spec (CommRingCat.of K)))),
    LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom →
    IsAffine G.X.left → AlgebraicGeometry.IsReduced G.X.left →
    ∀ (t : base K ⟶ G.X) (r : ℕ),
      r ≠ 0 → (r : K) ≠ 0 → t ^ r = 1 →
      ∃ (H : Grp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ G),
        IsClosedImmersion i.hom.hom.left ∧
        AlgebraicGeometry.IsReduced H.X.left ∧ IsCentralizer K G H t i

/-- The exact existing Domain, permitting a necessary finite field of
definition instead of silently asserting descent to the ambient base field. -/
def HasFiniteModel (K : Type) [Field K]
    (H : Grp (Over (Spec (CommRingCat.of K)))) (tau : End H) : Prop :=
  ∃ kH : Type, ∃ fieldH : Field kH,
    letI : Field kH := fieldH
    ∃ finiteH : Fintype kH,
      letI : Fintype kH := finiteH
      ∃ algebraH : Algebra kH K,
        letI : Algebra kH K := algebraH
        FiniteModelSteinbergR11.Domain kH K H tau

/-- Proposed inherited finite-model clause. The subgroup and its inclusion
are actual scheme data. The ambient Domain and commuting scheme square do
not assume a Lang solution, finite-point isomorphism or subgroup Domain. -/
def StableConnectedSubgroupFiniteModelStatement : Prop :=
  ∀ (k K : Type) [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    (G H : Grp (Over (Spec (CommRingCat.of K))))
    (sigma : End G) (tau : End H) (i : H ⟶ G),
    IsAffine G.X.left →
    FiniteModelSteinbergR11.Domain k K G sigma →
    IsClosedImmersion i.hom.hom.left →
    AlgebraicGeometry.IsReduced H.X.left → ConnectedSpace H.X.left →
    tau ≫ i = i ≫ sigma → HasFiniteModel K H tau

end Feit.ConnectedCentralizerFiniteModelStatementR56

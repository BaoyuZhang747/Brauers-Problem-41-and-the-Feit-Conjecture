import Feit.E8OriginalRestrictedRootApplicationR57
import Feit.E8OriginalAlgebraicRootPairR57

/-! Structural Target on the SAME original centralizer and the single
derived torus inclusion. The exact natural kernel, literal two-factor
root set, original root lifts and coroot square are native consequences.

This supplies the fixed carriers needed by the separately scoped original
isogeny source. Actual maximality and identification as H's restricted
root/coroot datum use the precise GM/Conrad original-model dictionary.
No inhabitant of OriginalPairIsogenyStatement, arbitrary Target theorem,
Frobenius lift, finite Carter form or HC application is asserted here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalPairTargetR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open E8OriginalPinnedRootDatumStatementR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open ConnectedCentralizerFiniteModelStatementR56

/-- The fixed original carrier, using the GIVEN q rather than selecting
another torus map or centralizer. This is structural data only. -/
def targetOfFactor
    (K : Type) [Field K]
    (Galg D H : Grp (Over (Spec (CommRingCat.of K)))) (j : D ⟶ Galg)
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (sD : base K ⟶ D.X) (b : base K ⟶ Galg.X)
    (i : H ⟶ Galg) (hi : IsClosedImmersion i.hom.hom.left)
    (hc : IsCentralizer K Galg H
      ((sD ≫ j.hom.hom) ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) i)
    (q : D ⟶ H) (hq : IsClosedImmersion q.hom.hom.left) : Target K L where
  ambient := Galg
  t := (sD ≫ j.hom.hom) ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom
  H := H
  inclusion := i
  closed := hi
  centralizer := hc
  D := D
  torusInclusion := q
  torusClosed := hq
  coordinates := coordinates

/-- Assemble the fixed original Target and its native application data
from one original torus-factor construction and the same root criterion. -/
theorem exists_original_pair_target
    (K : Type) [Field K]
    (Galg D H : Grp (Over (Spec (CommRingCat.of K)))) [IsCommMonObj D.X]
    (j : D ⟶ Galg) (hj : IsClosedImmersion j.hom.hom.left)
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (roots : Set L) (pairing : L → L → ℤ)
    {G : Type} [Group G] (eG : (base K ⟶ Galg.X) ≃* G)
    (U : L → Subgroup G)
    (source : OriginalPinnedRootMaps K Galg D j L coordinates roots pairing eG U)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    (basis : glued ≃+ L) (reflection : Fin 8 → Equiv.Perm L)
    (hreflection : ∀ i x, basis (simpleReflection i x) = reflection i (basis x))
    (hbase : ∀ i, basis (basisRoot i).val ∈ roots)
    (hstable : ∀ i x, x ∈ roots → reflection i x ∈ roots)
    (hcoverage : ∀ x ∈ roots, ∃ w : List (Fin 8), ∃ i : Fin 8,
      x = E8A4OriginalRootTransportR50.originalWord reflection w (basis (basisRoot i).val))
    (hnorm : ∀ x : glued, pairForm (basis x).val (basis x).val = pairForm x.val x.val)
    (sD : base K ⟶ D.X) (horder : orderOf sD = 5)
    (hrootKernel : rootPair.comap L.subtype ≤
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker)
    (b : base K ⟶ Galg.X)
    (i : H ⟶ Galg) (hi : IsClosedImmersion i.hom.hom.left)
    (hc : IsCentralizer K Galg H
      ((sD ≫ j.hom.hom) ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) i) :
    ∃ (q : D ⟶ H) (hq : IsClosedImmersion q.hom.hom.left),
      let M := targetOfFactor K Galg D H j L coordinates sD b i hi hc q hq
      M.torusInclusion ≫ M.inclusion =
        j ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom ∧
      ((M.coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K M.D).symm sD)).toAdd).ker =
          rootPair.comap L.subtype ∧
      (∀ x : L,
        (x ∈ roots ∧ ((M.coordinates.evaluation (CommAlgCat.of K K)
          ((AlgebraicSchemeBasePointsR8.pointEquiv K M.D).symm sD)).toAdd x).toMul = 1) ↔
          (∃ a c : Fin 5, a ≠ c ∧ x.val = (TypeADiagonalLatticesR8.root (Fin 5) a c, 0)) ∨
            (∃ a c : Fin 5, a ≠ c ∧ x.val = (0, TypeADiagonalLatticesR8.root (Fin 5) a c))) ∧
      (∀ (r : {x : L // x ∈ roots}), r.val.val ∈ rootPair →
        ∀ (A : CommAlgCat K) (a : A),
          ∃! h : (algSpec (CommRingCat.of K)).obj (op A) ⟶ M.H.X,
            h ≫ M.inclusion.hom.hom = source.rootMap r A (Multiplicative.ofAdd a) ≫
              (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) ∧
      (∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K) (a : Aˣ),
        (source.corootMap r A a ≫ M.torusInclusion.hom.hom) ≫ M.inclusion.hom.hom =
          (source.corootMap r A a ≫ j.hom.hom) ≫
            (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) ∧
      (∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K) (a : Aˣ) (x : L),
        ((M.coordinates.evaluation A (source.corootMap r A a)).toAdd x).toMul =
          a ^ pairing r.val x) := by
  obtain ⟨q, hq, hfac, hk, hvalues, hcoroot, hcharacters⟩ :=
    E8OriginalRestrictedRootApplicationR57.exists_original_restricted_root_data
      K Galg D H j hj L coordinates roots pairing eG U source hroot hself
        sD horder hrootKernel b i hi hc
  refine ⟨q, hq, hfac, hk, ?_, hvalues, hcoroot, hcharacters⟩
  intro x
  exact E8OriginalAlgebraicRootPairR57.original_algebraic_root_pair
    K D L coordinates hroot hself basis reflection hreflection roots hbase
      hstable hcoverage hnorm sD horder hrootKernel x

end Feit.E8OriginalPairTargetR57

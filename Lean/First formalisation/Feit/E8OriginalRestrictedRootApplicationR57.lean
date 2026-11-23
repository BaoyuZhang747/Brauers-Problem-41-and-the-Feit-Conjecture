import Feit.E8OriginalAlgebraicTorusKernelR57
import Feit.E8OriginalCentralizerRootValuesR57
import Feit.E8OriginalCentralizerTorusFactorR57

/-! The original restricted-root application on ONE algebraic torus and
ONE selected point/conjugator/centralizer. The native kernel identifies
which GIVEN roots vanish; their original values lift into the same H.
The single constructed torus inclusion carries the original coroot maps
with their unchanged all-algebra character evaluations and ambient square.

Actual maximal-torus/restricted-root-datum interpretation is the precise
GM/Conrad application on this same model. This theorem does not identify
an arbitrary natural family as a root datum, assert that its coroot maps
are H's root-datum coroots, or supply an isogeny/source inhabitant. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalRestrictedRootApplicationR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open E8OriginalPinnedRootDatumStatementR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open ConnectedCentralizerFiniteModelStatementR56

/-- Construct the same torus inclusion and the exact original root/coroot
squares required by the restricted-datum source application. -/
theorem exists_original_restricted_root_data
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
    (sD : base K ⟶ D.X) (horder : orderOf sD = 5)
    (hrootKernel : rootPair.comap L.subtype ≤
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker)
    (b : base K ⟶ Galg.X)
    (i : H ⟶ Galg) (hi : IsClosedImmersion i.hom.hom.left)
    (hc : IsCentralizer K Galg H
      ((sD ≫ j.hom.hom) ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) i) :
    ∃ q : D ⟶ H, IsClosedImmersion q.hom.hom.left ∧
      q ≫ i = j ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom ∧
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker =
          rootPair.comap L.subtype ∧
      (∀ (r : {x : L // x ∈ roots}), r.val.val ∈ rootPair →
        ∀ (A : CommAlgCat K) (a : A),
          ∃! h : (algSpec (CommRingCat.of K)).obj (op A) ⟶ H.X,
            h ≫ i.hom.hom = source.rootMap r A (Multiplicative.ofAdd a) ≫
              (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) ∧
      (∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K) (a : Aˣ),
        (source.corootMap r A a ≫ q.hom.hom) ≫ i.hom.hom =
          (source.corootMap r A a ≫ j.hom.hom) ≫
            (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) ∧
      (∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K) (a : Aˣ) (x : L),
        ((coordinates.evaluation A (source.corootMap r A a)).toAdd x).toMul =
          a ^ pairing r.val x) := by
  obtain ⟨q, hq, hfac⟩ :=
    E8OriginalCentralizerTorusFactorR57.exists_original_torus_factor
      K Galg D H j hj sD b i hi hc
  have hk := E8OriginalAlgebraicTorusKernelR57.original_algebraic_point_kernel
    K D L coordinates hroot hself sD horder hrootKernel
  refine ⟨q, hq, hfac, hk, ?_, ?_, source.coroot_evaluation⟩
  · intro r hr A a
    have hv : ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd r.val).toMul = 1 := by
      change r.val ∈ ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker
      rw [hk]
      exact hr
    exact E8OriginalCentralizerRootValuesR57.original_conjugated_root_value_lift
      K Galg D j L coordinates roots pairing eG U source sD r hv b H i hc A a
  · intro r A a
    have hf : q.hom.hom ≫ i.hom.hom = j.hom.hom ≫
        (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom :=
      congrArg (fun f : D ⟶ Galg => f.hom.hom) hfac
    calc
      (source.corootMap r A a ≫ q.hom.hom) ≫ i.hom.hom =
          source.corootMap r A a ≫ (q.hom.hom ≫ i.hom.hom) := Category.assoc _ _ _
      _ = source.corootMap r A a ≫ (j.hom.hom ≫
          (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) :=
        congrArg (fun f => source.corootMap r A a ≫ f) hf
      _ = (source.corootMap r A a ≫ j.hom.hom) ≫
          (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom :=
        (Category.assoc _ _ _).symm

end Feit.E8OriginalRestrictedRootApplicationR57

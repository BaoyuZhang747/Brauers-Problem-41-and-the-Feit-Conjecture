import Feit.E8OriginalPinnedRootDatumStatementR57
import Feit.E8OriginalCentralizerTransportR56
import Feit.SpecialLinearSchemeInnerTranslationR8

/-! Original restriction on the SAME algebraic torus and point.
Naturality carries an original annihilated character to every test algebra.
The pinned torus-root identity then proves centralization. The SAME inner-b
conjugation and full centralizer property yield the unique point in H.
No root-centralization, chosen H-point or restricted root-datum outcome is
an input. The precise original pinned dictionary remains a source input.
This is not a proof that arbitrary natural families form a reductive root
datum, nor an A4-pair isogeny or finite-form/HC identification. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalCentralizerRootValuesR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open E8OriginalPinnedRootDatumStatementR57 TypeA4PairGlueLatticeR20
open ConnectedCentralizerFiniteModelStatementR56

variable (K : Type) [Field K]
  (Galg D : Grp (Over (Spec (CommRingCat.of K)))) (j : D ⟶ Galg)
  (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
  (roots : Set L) (pairing : L → L → ℤ)
  {G : Type} [Group G] (eG : (base K ⟶ Galg.X) ≃* G)
  (U : L → Subgroup G)
  (source : OriginalPinnedRootMaps K Galg D j L coordinates roots pairing eG U)

/-- An original annihilated root centralizes the SAME point on every
affine test algebra; the scalar identity is transported by naturality. -/
theorem original_root_value_centralizes
    (sD : base K ⟶ D.X) (r : {x : L // x ∈ roots})
    (hroot : ((coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd r.val).toMul = 1)
    (A : CommAlgCat K) (a : A) :
    Commute (source.rootMap r A (Multiplicative.ofAdd a))
      (baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ (sD ≫ j.hom.hom)) := by
  let f : CommAlgCat.of K K ⟶ A := CommAlgCat.ofHom (Algebra.ofId K A)
  let x := (AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD
  have hs : (AlgebraicSchemeBasePointsR8.baseIso K).hom ≫ x = sD :=
    (AlgebraicSchemeBasePointsR8.pointEquiv K D).apply_symm_apply sD
  have hbase : baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ sD =
      (algSpec (CommRingCat.of K)).map f.op ≫ x := by
    rw [← hs, ← Category.assoc, SpecialLinearSchemeInnerTranslationR8.base_map]
  let tA := baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ sD
  have hvalue : ((coordinates.evaluation A tA).toAdd r.val).toMul = 1 := by
    change ((coordinates.evaluation A
      (baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ sD)).toAdd r.val).toMul = 1
    rw [hbase]
    have hn := coordinates.naturality (CommAlgCat.of K K) A f x r.val
    have hx : ((coordinates.evaluation (CommAlgCat.of K K) x).toAdd r.val).toMul = 1 := hroot
    rw [hx, map_one] at hn
    exact hn
  have hconj := source.torus_root_conjugation r A tA a
  rw [hvalue, Units.val_one, one_mul] at hconj
  have hm := congrArg (fun z => z * (tA ≫ j.hom.hom)) hconj
  have hc : Commute (tA ≫ j.hom.hom)
      (source.rootMap r A (Multiplicative.ofAdd a)) := by
    change (tA ≫ j.hom.hom) * source.rootMap r A (Multiplicative.ofAdd a) =
      source.rootMap r A (Multiplicative.ofAdd a) * (tA ≫ j.hom.hom)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm
  simpa only [tA, Category.assoc] using hc.symm

/-- The same original root value, conjugated by the already selected b,
has a unique lift into the GIVEN full centralizer on every test algebra. -/
theorem original_conjugated_root_value_lift
    (sD : base K ⟶ D.X) (r : {x : L // x ∈ roots})
    (hroot : ((coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd r.val).toMul = 1)
    (b : base K ⟶ Galg.X)
    (H : Grp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ Galg)
    (hc : IsCentralizer K Galg H
      ((sD ≫ j.hom.hom) ≫ (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom) i)
    (A : CommAlgCat K) (a : A) :
    ∃! h : (algSpec (CommRingCat.of K)).obj (op A) ⟶ H.X,
      h ≫ i.hom.hom = source.rootMap r A (Multiplicative.ofAdd a) ≫
        (GroupSchemeImageNormalizerR8.innerIso K Galg b).hom.hom.hom := by
  let v := (algSpec (CommRingCat.of K)).obj (op A)
  let c := GroupSchemeImageNormalizerR8.innerIso K Galg b
  let post : (v ⟶ Galg.X) →* (v ⟶ Galg.X) :=
    { toFun := fun x => x ≫ c.hom.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun x y => MonObj.mul_comp x y _ }
  have h0 := original_root_value_centralizes K Galg D j L coordinates roots pairing eG U
    source sD r hroot A a
  have h1 := h0.map post
  change Commute (source.rootMap r A (Multiplicative.ofAdd a) ≫ c.hom.hom.hom)
    ((baseMap K v ≫ (sD ≫ j.hom.hom)) ≫ c.hom.hom.hom) at h1
  rw [Category.assoc] at h1
  exact (hc v _).mp h1

end Feit.E8OriginalCentralizerRootValuesR57

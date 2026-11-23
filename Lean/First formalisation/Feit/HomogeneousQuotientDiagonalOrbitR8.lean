import Feit.HomogeneousQuotientOrbitR8
import Feit.HomogeneousQuotientSubgroupIsoR8
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! For the same subgroup in both coordinates the canonical full
intersection orbit is exactly the diagonal of its actual homogeneous
quotient. This identifies the noninitial orbit factors in the skew
comparison as genuine diagonal schemes, not just sets of points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientDiagonalOrbitR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientOrbitR8
variable (k : Type) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G)
variable (hi : IsClosedImmersion i.hom.hom.left)

def subgroupIso : GroupSchemeIntersectionR8.group k i i ≅ H := by
  have heq : pullback.fst i i = pullback.snd i i := by
    have hc := pullback.condition (f:=i) (g:=i)
    letI := hi
    letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
    letI : Mono i := (Grp.forget (Over (Spec (CommRingCat.of k)))).mono_of_mono_map
      (show Mono i.hom.hom from inferInstance)
    exact (cancel_mono i).mp hc
  refine { hom := pullback.fst i i
           inv := pullback.lift (𝟙 H) (𝟙 H) (by simp only [Category.id_comp])
           hom_inv_id := ?_
           inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · change (pullback.fst i i ≫ pullback.lift (𝟙 H) (𝟙 H) _) ≫ pullback.fst i i =
        (𝟙 (pullback i i)) ≫ pullback.fst i i
      simp only [Category.assoc,pullback.lift_fst,Category.comp_id,Category.id_comp]
    · change (pullback.fst i i ≫ pullback.lift (𝟙 H) (𝟙 H) _) ≫ pullback.snd i i =
        (𝟙 (pullback i i)) ≫ pullback.snd i i
      simp only [Category.assoc,pullback.lift_snd,Category.comp_id,Category.id_comp]
      exact heq
  · exact pullback.lift_fst _ _ _

theorem subgroupIso_square : (subgroupIso k i hi).hom ≫ i=
    GroupSchemeIntersectionR8.inclusion k i i := rfl

variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (Q : QuotientData k G H i)

def orbitIso : (intersectionQuotient k i i hi hi hft hqc haff hQuotient).quotient ≅
    Q.quotient :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso k
    (intersectionQuotient k i i hi hi hft hqc haff hQuotient) Q
    (subgroupIso k i hi) (subgroupIso_square k i hi)

theorem orbitIso_square :
    (intersectionQuotient k i i hi hi hft hqc haff hQuotient).quotientMap ≫
      (orbitIso k i hi hft hqc haff hQuotient Q).hom=Q.quotientMap :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso_square k _ _ _ _

theorem canonicalOrbit_diagonal :
    canonicalOrbit k i i hi hi hft hqc haff hQuotient Q Q=
      (orbitIso k i hi hft hqc haff hQuotient Q).hom ≫
        prod.lift (𝟙 Q.quotient) (𝟙 Q.quotient) := by
  apply HomogeneousQuotientDescentR8.hom_ext k
    (intersectionQuotient k i i hi hi hft hqc haff hQuotient)
  rw [canonicalOrbit_square,←Category.assoc,orbitIso_square]
  simp only [prod.comp_lift,Category.comp_id]

end Feit.HomogeneousQuotientDiagonalOrbitR8

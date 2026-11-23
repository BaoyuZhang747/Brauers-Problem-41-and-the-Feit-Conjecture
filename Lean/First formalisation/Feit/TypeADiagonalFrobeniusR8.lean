import Feit.TypeADiagonalTorusRepresentationR8
import Feit.IntegerWeightSchemeCocharacterR6

/-! Literal signed-power/permutation maps on the actual SL diagonal
character lattice and its projective dual. Both directions are integral
forward maps. Their adjointness, group-algebra pullbacks and actual Spec
morphisms retain the opposite permutation; no inverse Frobenius morphism
or series comparison is assumed. -/
noncomputable section
open scoped BigOperators Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeADiagonalFrobeniusR8
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : Equiv.Perm I) (Q : ℤ)

def coordinatePullback : (I→ℤ)→+(I→ℤ) where
  toFun a := fun i=>Q*a (e i)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add]

def characterPullback : Character I→+Character I :=
  QuotientAddGroup.lift _ ((classOf I).comp (coordinatePullback I e Q)) (by
    rintro _ ⟨c,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨Q*c,rfl⟩)

@[simp] theorem characterPullback_class (a : I→ℤ) :
    characterPullback I e Q (classOf I a)=classOf I (fun i=>Q*a (e i)) := rfl

def cocharacterPush : Cocharacter I→+Cocharacter I where
  toFun y := ⟨fun i=>Q*y.val (e.symm i),by
    change (∑i,Q*y.val (e.symm i))=0
    rw [←Finset.mul_sum,Equiv.sum_comp]
    have hy : ∑i,y.val i=0 := y.property
    rw [hy,mul_zero]⟩
  map_zero' := by apply Subtype.ext; funext i; simp
  map_add' y z := by apply Subtype.ext; funext i; simp [mul_add]

@[simp] theorem cocharacterPush_val (y : Cocharacter I) (i : I) :
    (cocharacterPush I e Q y).val i=Q*y.val (e.symm i) := rfl

/-- The projective dual pullback is the actual transpose integer map. -/
theorem pairing_adjoint (x : Character I) (y : Cocharacter I) :
    pairing I (characterPullback I e Q x) y=pairing I x (cocharacterPush I e Q y) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  change (∑i,(Q*a (e i))*y.val i)=(∑i,a i*(Q*y.val (e.symm i)))
  calc
    _=(∑i,a (e i)*(Q*y.val i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _=_ := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp e (fun i=>a i*(Q*y.val (e.symm i))))

variable (T : Type*) [CommGroup T]

def specialPointMap (t : DiagonalSL I T) : DiagonalSL I T :=
  ⟨fun i=>t.val (e.symm i)^Q,by
    change (∏i,t.val (e.symm i)^Q)=1
    rw [Finset.prod_zpow,Equiv.prod_comp]
    have ht : ∏i,t.val i=1 := t.property
    rw [ht,one_zpow]⟩

theorem special_evaluation (t : DiagonalSL I T) (x : Character I) :
    evaluate I T (specialPointMap I e Q T t) x=
      evaluate I T t (characterPullback I e Q x) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  apply Additive.toMul.injective
  change (∏i,(t.val (e.symm i)^Q)^a i)=(∏i,t.val i^(Q*a (e i)))
  simp only [←zpow_mul]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp e (fun i=>t.val (e.symm i)^(Q*a i))).symm

/-- On the projective dual, the corresponding point permutation is e^-1,
while the signed power Q remains a forward power. -/
theorem projective_evaluation (t : I→T) (y : Cocharacter I) :
    projectiveEvaluationRaw I T (fun i=>t (e i)^Q) y=
      projectiveEvaluationRaw I T t (cocharacterPush I e Q y) := by
  apply Additive.toMul.injective
  change (∏i,(t (e i)^Q)^y.val i)=(∏i,t i^(Q*y.val (e.symm i)))
  simp only [←zpow_mul]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp e (fun i=>t i^(Q*y.val (e.symm i))))

section AlgebraicMaps
universe u
variable (K : Type u) [Field K]
variable (J : Type u) [Fintype J] [DecidableEq J]
variable (p : Equiv.Perm J) (q : ℤ)

def specialPullback : SpecialCoordinateRing J K→ₐc[K]SpecialCoordinateRing J K :=
  AddMonoidAlgebra.mapDomainBialgHom K (characterPullback J p q)

def projectivePullback : ProjectiveCoordinateRing J K→ₐc[K]ProjectiveCoordinateRing J K :=
  AddMonoidAlgebra.mapDomainBialgHom K (cocharacterPush J p q)

theorem specialPullback_monomial (x : Character J) :
    specialPullback K J p q (AddMonoidAlgebra.single x 1)=
      AddMonoidAlgebra.single (characterPullback J p q x) 1 :=
  AddMonoidAlgebra.mapDomainBialgHom_single (characterPullback J p q) x 1

theorem projectivePullback_monomial (y : Cocharacter J) :
    projectivePullback K J p q (AddMonoidAlgebra.single y 1)=
      AddMonoidAlgebra.single (cocharacterPush J p q y) 1 :=
  AddMonoidAlgebra.mapDomainBialgHom_single (cocharacterPush J p q) y 1

abbrev specialTorus : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (Opposite.op (CommHopfAlgCat.of K (SpecialCoordinateRing J K)))

abbrev projectiveTorus : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (Opposite.op (CommHopfAlgCat.of K (ProjectiveCoordinateRing J K)))

def specialWord : specialTorus K J⟶specialTorus K J :=
  (hopfSpec (CommRingCat.of K)).map
    (Quiver.Hom.op (CommHopfAlgCat.ofHom (specialPullback K J p q)))

def projectiveWord : projectiveTorus K J⟶projectiveTorus K J :=
  (hopfSpec (CommRingCat.of K)).map
    (Quiver.Hom.op (CommHopfAlgCat.ofHom (projectivePullback K J p q)))

theorem specialWord_underlying : (specialWord K J p q).hom.hom.left=
    Spec.map (CommRingCat.ofHom (specialPullback K J p q).toAlgHom.toRingHom) := rfl

theorem projectiveWord_underlying : (projectiveWord K J p q).hom.hom.left=
    Spec.map (CommRingCat.ofHom (projectivePullback K J p q).toAlgHom.toRingHom) := rfl

end AlgebraicMaps
end Feit.TypeADiagonalFrobeniusR8

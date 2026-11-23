import Feit.TypeAProductRootDatumR8
import Feit.TypeADiagonalFrobeniusR8

/-! Coordinate rings and literal points of the finite product of the
determinant-one and projective diagonal tori. The product has one independent
common-scalar quotient per factor. The two word maps have opposite factor
permutations and forward signed powers, with the integral adjoint square
proved from monomials. No cyclic-series recognition is assumed. -/
noncomputable section
open scoped BigOperators Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductTorusR8
open TypeADiagonalLatticesR8 TypeABlockRootDatumR8
open TypeADiagonalTorusRepresentationR8 TypeADiagonalFrobeniusR8
variable (J : Type*) [Fintype J] [DecidableEq J]

def sumHomEquiv (M N : Type*) [AddCommGroup M] [AddCommGroup N] :
    ((J→M)→+N) ≃ (J→(M→+N)) where
  toFun f j := f.comp (LinearMap.single ℤ (fun _ : J=>M) j).toAddMonoidHom
  invFun f :=
    { toFun := fun x=>∑j,f j (x j)
      map_zero' := by simp
      map_add' := by intros; simp [Finset.sum_add_distrib] }
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    change (∑j,f (Pi.single j (x j)))=f x
    rw [←map_sum,Finset.univ_sum_single]
  right_inv f := by
    funext j
    apply AddMonoidHom.ext
    intro x
    change (∑ k,f k ((Pi.single j x : J→M) k))=f j x
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      simp [Pi.single_apply,hkj]
    · simp

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (T : Type*) [CommGroup T]

abbrev SpecialPoints := J→DiagonalSL I T
abbrev ProjectivePoints := J→ProjectiveDiagonal I T

def specialEvaluationEquiv :
    SpecialPoints J I T ≃ ((J→Character I)→+Additive T) :=
  (Equiv.piCongrRight (fun _ : J=>specialPointsEquiv I T)).trans
    (sumHomEquiv J (Character I) (Additive T)).symm

def projectiveEvaluationEquiv (i₀ : I) :
    ProjectivePoints J I T ≃ ((J→Cocharacter I)→+Additive T) :=
  (Equiv.piCongrRight (fun _ : J=>
    (projectivePointsEquiv I T i₀).toEquiv.trans Multiplicative.toAdd)).trans
    (sumHomEquiv J (Cocharacter I) (Additive T)).symm

theorem specialEvaluationEquiv_apply (t : SpecialPoints J I T) (x : J→Character I) :
    specialEvaluationEquiv J I T t x=∑j,evaluate I T (t j) (x j) := rfl

theorem projectiveEvaluationEquiv_apply (i₀ : I) (t : ProjectivePoints J I T)
    (y : J→Cocharacter I) :
    projectiveEvaluationEquiv J I T i₀ t y=
      ∑j,(projectiveEvaluation I T (t j)).toAdd (y j) := rfl

variable (p : Equiv.Perm J) (e : J→Equiv.Perm I) (Q : J→ℤ)

def primalPullback : (J→Character I)→+(J→Character I) where
  toFun x := fun j=>characterPullback I (e j) (Q j) (x (p j))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def oppositePullback : (J→Cocharacter I)→+(J→Cocharacter I) where
  toFun y := fun j=>cocharacterPush I (e (p.symm j)) (Q (p.symm j)) (y (p.symm j))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem opposite_adjoint (x : J→Character I) (y : J→Cocharacter I) :
    TypeAProductRootDatumR8.productPairing J I (primalPullback J I p e Q x) y=
      TypeAProductRootDatumR8.productPairing J I x (oppositePullback J I p e Q y) := by
  change (∑j,pairing I (characterPullback I (e j) (Q j) (x (p j))) (y j))=_
  simp_rw [pairing_adjoint]
  simpa only [TypeAProductRootDatumR8.productPairing_apply,oppositePullback,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Equiv.symm_apply_apply] using
    (Equiv.sum_comp p (fun j=>pairing I (x j)
      (cocharacterPush I (e (p.symm j)) (Q (p.symm j)) (y (p.symm j)))))

def specialPointMap (t : SpecialPoints J I T) : SpecialPoints J I T :=
  fun j=>TypeADiagonalFrobeniusR8.specialPointMap I (e (p.symm j)) (Q (p.symm j)) T
    (t (p.symm j))

theorem specialPointMap_evaluation (t : SpecialPoints J I T) (x : J→Character I) :
    specialEvaluationEquiv J I T (specialPointMap J I T p e Q t) x=
      specialEvaluationEquiv J I T t (primalPullback J I p e Q x) := by
  change (∑j,evaluate I T
    (TypeADiagonalFrobeniusR8.specialPointMap I (e (p.symm j)) (Q (p.symm j)) T
      (t (p.symm j))) (x j))=_
  simp_rw [special_evaluation]
  simpa only [specialEvaluationEquiv_apply,primalPullback,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,Equiv.symm_apply_apply] using
    (Equiv.sum_comp p (fun j=>evaluate I T (t (p.symm j))
      (characterPullback I (e (p.symm j)) (Q (p.symm j)) (x j)))).symm

/-- The projective word is defined on the actual per-factor scalar quotient
through its proved character representation. The following representative
formula identifies it with literal forward powers and the opposite cycle. -/
def projectivePointMap (i₀ : I) (t : ProjectivePoints J I T) : ProjectivePoints J I T :=
  (projectiveEvaluationEquiv J I T i₀).symm
    ((projectiveEvaluationEquiv J I T i₀ t).comp (oppositePullback J I p e Q))

theorem projectivePointMap_evaluation (i₀ : I) (t : ProjectivePoints J I T)
    (y : J→Cocharacter I) :
    projectiveEvaluationEquiv J I T i₀ (projectivePointMap J I T p e Q i₀ t) y=
      projectiveEvaluationEquiv J I T i₀ t (oppositePullback J I p e Q y) := by
  exact congrArg (fun f : (J→Cocharacter I)→+Additive T=>f y)
    ((projectiveEvaluationEquiv J I T i₀).apply_symm_apply _)

theorem projectivePointMap_representative (i₀ : I) (t : J→I→T) :
    projectivePointMap J I T p e Q i₀
      (fun j=>QuotientGroup.mk' (commonScalar I T).range (t j))=
    fun j=>QuotientGroup.mk' (commonScalar I T).range
      (fun i=>t (p j) (e j i)^(Q j)) := by
  apply (projectiveEvaluationEquiv J I T i₀).injective
  apply AddMonoidHom.ext
  intro y
  rw [projectivePointMap_evaluation]
  change (∑j,projectiveEvaluationRaw I T (t j)
    (cocharacterPush I (e (p.symm j)) (Q (p.symm j)) (y (p.symm j))))=
    (∑j,projectiveEvaluationRaw I T (fun i=>t (p j) (e j i)^Q j) (y j))
  simp_rw [projective_evaluation]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp p (fun j=>projectiveEvaluationRaw I T (t j)
      (cocharacterPush I (e (p.symm j)) (Q (p.symm j)) (y (p.symm j))))).symm

section Coordinates
variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

abbrev SpecialCoordinateRing := AddMonoidAlgebra K (J→Character I)
abbrev ProjectiveCoordinateRing := AddMonoidAlgebra K (J→Cocharacter I)

def specialCoordinatePoints :
    (SpecialCoordinateRing J I K→ₐ[K]A) ≃ SpecialPoints J I Aˣ :=
  (groupAlgebraPoints K A (J→Character I)).trans (specialEvaluationEquiv J I Aˣ).symm

def projectiveCoordinatePoints (i₀ : I) :
    (ProjectiveCoordinateRing J I K→ₐ[K]A) ≃ ProjectivePoints J I Aˣ :=
  (groupAlgebraPoints K A (J→Cocharacter I)).trans (projectiveEvaluationEquiv J I Aˣ i₀).symm

end Coordinates

section SchemeMaps
universe u
variable (K : Type u) [Field K]
variable (S R : Type u) [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
variable (v : Equiv.Perm S) (f : S→Equiv.Perm R) (q : S→ℤ)

def specialPullback : SpecialCoordinateRing S R K→ₐc[K]SpecialCoordinateRing S R K :=
  AddMonoidAlgebra.mapDomainBialgHom K (primalPullback S R v f q)

def projectivePullback : ProjectiveCoordinateRing S R K→ₐc[K]ProjectiveCoordinateRing S R K :=
  AddMonoidAlgebra.mapDomainBialgHom K (oppositePullback S R v f q)

abbrev specialTorus : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (Opposite.op (CommHopfAlgCat.of K (SpecialCoordinateRing S R K)))

abbrev projectiveTorus : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (Opposite.op (CommHopfAlgCat.of K (ProjectiveCoordinateRing S R K)))

def specialWord : specialTorus K S R⟶specialTorus K S R :=
  (hopfSpec (CommRingCat.of K)).map
    (Quiver.Hom.op (CommHopfAlgCat.ofHom (specialPullback K S R v f q)))

def projectiveWord : projectiveTorus K S R⟶projectiveTorus K S R :=
  (hopfSpec (CommRingCat.of K)).map
    (Quiver.Hom.op (CommHopfAlgCat.ofHom (projectivePullback K S R v f q)))

end SchemeMaps
end Feit.TypeAProductTorusR8

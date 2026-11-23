import Feit.TypeAFactorReversalWordsR9

/-! Underlying scheme squares for the genuine factor-reversal isomorphisms
and the actual torus word endomorphisms. These follow contravariantly from
the proved coordinate-bialgebra squares. No inverse Frobenius occurs. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAFactorReversalSchemeSquareR9
open CycleFactorReversalR9 TypeAFactorReversalSchemesR9 TypeAFactorReversalWordsR9
open TypeAProductTorusR8
variable (r : ℕ) (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (p : Equiv.Perm (Index r)) (e : Index r→Equiv.Perm I) (Q : Index r→ℤ)

theorem special_scheme_square :
    (specialIso r K I).hom.hom.hom.left ≫ (specialWord K (Index r) I p e Q).hom.hom.left=
      (specialWord K (Index r) I (conjugate r p) (reverse r e) (reverse r Q)).hom.hom.left ≫
        (specialIso r K I).hom.hom.hom.left := by
  have h := congrArg (fun f : SpecialCoordinateRing (Index r) I K→ₐc[K]
      SpecialCoordinateRing (Index r) I K=>f.toAlgHom.toRingHom)
    (special_coordinate_square r p K I e Q)
  change (specialCoordinateEquiv r K I).toAlgEquiv.toRingHom.comp
      (specialPullback K (Index r) I p e Q).toAlgHom.toRingHom=
    (specialPullback K (Index r) I (conjugate r p) (reverse r e) (reverse r Q)).toAlgHom.toRingHom.comp
      (specialCoordinateEquiv r K I).toAlgEquiv.toRingHom at h
  change Spec.map (CommRingCat.ofHom (specialCoordinateEquiv r K I).toAlgEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (specialPullback K (Index r) I p e Q).toAlgHom.toRingHom)=
    Spec.map (CommRingCat.ofHom
      (specialPullback K (Index r) I (conjugate r p) (reverse r e) (reverse r Q)).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (specialCoordinateEquiv r K I).toAlgEquiv.toRingHom)
  simpa only [CommRingCat.ofHom_comp,Spec.map_comp] using
    congrArg (fun f=>Spec.map (CommRingCat.ofHom f)) h

theorem projective_scheme_square :
    (projectiveIso r K I).hom.hom.hom.left ≫ (projectiveWord K (Index r) I p e Q).hom.hom.left=
      (projectiveWord K (Index r) I (conjugate r p) (reverse r e) (reverse r Q)).hom.hom.left ≫
        (projectiveIso r K I).hom.hom.hom.left := by
  have h := congrArg (fun f : ProjectiveCoordinateRing (Index r) I K→ₐc[K]
      ProjectiveCoordinateRing (Index r) I K=>f.toAlgHom.toRingHom)
    (projective_coordinate_square r p K I e Q)
  change (projectiveCoordinateEquiv r K I).toAlgEquiv.toRingHom.comp
      (projectivePullback K (Index r) I p e Q).toAlgHom.toRingHom=
    (projectivePullback K (Index r) I (conjugate r p) (reverse r e) (reverse r Q)).toAlgHom.toRingHom.comp
      (projectiveCoordinateEquiv r K I).toAlgEquiv.toRingHom at h
  change Spec.map (CommRingCat.ofHom (projectiveCoordinateEquiv r K I).toAlgEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (projectivePullback K (Index r) I p e Q).toAlgHom.toRingHom)=
    Spec.map (CommRingCat.ofHom
      (projectivePullback K (Index r) I (conjugate r p) (reverse r e) (reverse r Q)).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (projectiveCoordinateEquiv r K I).toAlgEquiv.toRingHom)
  simpa only [CommRingCat.ofHom_comp,Spec.map_comp] using
    congrArg (fun f=>Spec.map (CommRingCat.ofHom f)) h

end Feit.TypeAFactorReversalSchemeSquareR9

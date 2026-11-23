import Feit.SpecialLinearLeviCoordinatePowerR8
import Feit.SpecialLinearLeviPrimeWordR8
import Feit.AffineSchemeInjectiveImageR8

/-! The genuine corrected prime word has full schematic image on the SAME
equality-weight Levi. Its coordinate pullback factors through the proved
relative prime-power injection and an actual matrix automorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearLeviPrimeImageR8
open SpecialLinearWeightBlocksR6 SpecialLinearCentralizerCoordinateR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearLeviCoordinatePowerR8
open SpecialLinearLeviPolynomialR8 GeneralLinearInnerSchemeR7
open SpecialLinearFrobeniusConjugacySchemeR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (b : Bool) (v : Equiv.Perm I)
  (hv : ∀ i j,w (v i)=w (v j) ↔ w i=w j)
  (D : GeneralLinearGroup I L)
  (hD : D∈GeneralLinearWeightCentralizerR6.centralizer I w L)
local instance coordinateCommRing : CommRing (SpecialRing L I w) := inferInstance
local instance coordinateAlgebra : Algebra L (SpecialRing L I w) := inferInstance
local instance specialAffine : IsAffine (specialGroup L I w).X.left := by
  change IsAffine (Spec (CommRingCat.of (SpecialRing L I w)))
  infer_instance

def ambientTransform (A : Type) [CommRing A] [Algebra L A] :
    MulAut (SpecialLinearGroup I A) :=
  (if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A else 1).trans
    ((SpecialLinearCorrectedGraphR6.reindex I A v).trans
      (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)))

include hv hD in
theorem transform_mem (A : Type) [CommRing A] [Algebra L A]
    (g : SpecialLinearGroup I A) (hg : g∈specialCentralizer I w A) :
    ambientTransform L I b v D A g∈specialCentralizer I w A := by
  have hgraph : (if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A else 1) g
      ∈specialCentralizer I w A := by
    cases b
    · exact hg
    · exact inverseTranspose_mem I w A g hg
  have hr := reindex_mem I w A v hv _ hgraph
  have hd := (GeneralLinearWeightCentralizerR6.map I w (algebraMap L A) ⟨D,hD⟩).property
  change SpecialLinearGroup.toGL
    (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)
      (SpecialLinearCorrectedGraphR6.reindex I A v
        ((if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A else 1) g)))
      ∈GeneralLinearWeightCentralizerR6.centralizer I w A
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  exact (GeneralLinearWeightCentralizerR6.centralizer I w A).mul_mem
    ((GeneralLinearWeightCentralizerR6.centralizer I w A).mul_mem hd hr)
    ((GeneralLinearWeightCentralizerR6.centralizer I w A).inv_mem hd)

include hv hD in
theorem transform_symm_mem (A : Type) [CommRing A] [Algebra L A]
    (g : SpecialLinearGroup I A) (hg : g∈specialCentralizer I w A) :
    (ambientTransform L I b v D A).symm g∈specialCentralizer I w A := by
  have hd := (GeneralLinearWeightCentralizerR6.map I w (algebraMap L A) ⟨D,hD⟩).property
  have hc : (SpecialLinearConjugateCoordinatesR7.conjugation I A
      (baseMatrix L I D A)).symm g∈specialCentralizer I w A := by
    have he : (SpecialLinearConjugateCoordinatesR7.conjugation I A
        (baseMatrix L I D A)).symm g=
        SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)⁻¹ g := by
      apply Subtype.ext
      rfl
    change SpecialLinearGroup.toGL _∈GeneralLinearWeightCentralizerR6.centralizer I w A
    rw [he,SpecialLinearConjugateCoordinatesR7.conjugation_toGL,inv_inv]
    exact (GeneralLinearWeightCentralizerR6.centralizer I w A).mul_mem
      ((GeneralLinearWeightCentralizerR6.centralizer I w A).mul_mem
        ((GeneralLinearWeightCentralizerR6.centralizer I w A).inv_mem hd) hg) hd
  have hvi : ∀i j,w (v.symm i)=w (v.symm j) ↔ w i=w j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (hv (v.symm i) (v.symm j)).symm
  have hr := reindex_mem I w A v.symm hvi _ hc
  cases b
  · exact hr
  · exact inverseTranspose_mem I w A _ hr

def transform (A : Type) [CommRing A] [Algebra L A] :
    MulAut (specialCentralizer I w A) where
  toFun g := ⟨ambientTransform L I b v D A g.val,transform_mem L I w b v hv D hD A _ g.property⟩
  invFun g := ⟨(ambientTransform L I b v D A).symm g.val,
    transform_symm_mem L I w b v hv D hD A _ g.property⟩
  left_inv g := Subtype.ext ((ambientTransform L I b v D A).left_inv g.val)
  right_inv g := Subtype.ext ((ambientTransform L I b v D A).right_inv g.val)
  map_mul' g h := Subtype.ext ((ambientTransform L I b v D A).map_mul g.val h.val)

theorem transform_natural (A B : Type) [CommRing A] [CommRing B]
    [Algebra L A] [Algebra L B] (f : A →ₐ[L] B) (g : specialCentralizer I w A) :
    specialMap I w f.toRingHom (transform L I w b v hv D hD A g)=
      transform L I w b v hv D hD B (specialMap I w f.toRingHom g) := by
  apply Subtype.ext
  have hconj (s : SpecialLinearGroup I A) :
      SpecialLinearGroup.map f.toRingHom
        (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A) s)=
      SpecialLinearConjugateCoordinatesR7.conjugation I B (baseMatrix L I D B)
        (SpecialLinearGroup.map f.toRingHom s) := by
    apply SpecialLinearGroup.toGL_injective
    rw [SpecialLinearConjugateCoordinatesR7.toGL_map,
      SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
      SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
    simp only [map_mul,map_inv,baseMatrix_natural L I D A B f,
      SpecialLinearConjugateCoordinatesR7.toGL_map]
  change SpecialLinearGroup.map f.toRingHom
    (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)
      (SpecialLinearCorrectedGraphR6.reindex I A v
        ((if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A else 1) g.val)))=
    SpecialLinearConjugateCoordinatesR7.conjugation I B (baseMatrix L I D B)
      (SpecialLinearCorrectedGraphR6.reindex I B v
        ((if b then SpecialLinearCorrectedGraphR6.inverseTranspose I B else 1)
          (SpecialLinearGroup.map f.toRingHom g.val)))
  rw [hconj,SpecialLinearPolynomialActionsR8.reindex_natural I A B]
  apply congrArg (SpecialLinearConjugateCoordinatesR7.conjugation I B (baseMatrix L I D B))
  apply congrArg (SpecialLinearCorrectedGraphR6.reindex I B v)
  cases b
  · rfl
  · exact SpecialLinearPolynomialActionsR8.graph_natural I A B f.toRingHom g.val

def transformPullback : SpecialRing L I w →ₐ[L] SpecialRing L I w :=
  fromSpecial L I w (transform L I w b v hv D hD _ (universal L I w))

theorem transformPullback_points {A : Type} [CommRing A] [Algebra L A]
    (f : SpecialRing L I w →ₐ[L] A) :
    toSpecial L I w (f.comp (transformPullback L I w b v hv D hD))=
      transform L I w b v hv D hD A (toSpecial L I w f) := by
  rw [toSpecial_comp,transformPullback,toSpecial_fromSpecial,transform_natural]
  have h : specialMap I w f.toRingHom (universal L I w)=toSpecial L I w f := by
    simpa only [universal,AlgHom.comp_id] using
      (toSpecial_comp L I w (AlgHom.id L _) f).symm
  rw [h]

theorem transformPullback_injective :
    Function.Injective (transformPullback L I w b v hv D hD) := by
  let g := (transform L I w b v hv D hD (SpecialRing L I w)).symm (universal L I w)
  have hleft : (fromSpecial L I w g).comp (transformPullback L I w b v hv D hD)=
      AlgHom.id L _ := by
    apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L I w).injective
    change toSpecial L I w _=universal L I w
    rw [transformPullback_points,toSpecial_fromSpecial]
    exact (transform L I w b v hv D hD _).apply_symm_apply _
  intro x y hxy
  exact (AlgHom.congr_fun hleft x).symm.trans
    ((congrArg (fromSpecial L I w g) hxy).trans (AlgHom.congr_fun hleft y))

variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)

def wordPullback : SpecialRing L I w →ₐ[L] SpecialRing L I w :=
  (SpecialLinearLeviCoordinatePowerR8.pullback L I w p k).comp
    (transformPullback L I w b v hv D hD)

theorem wordPullback_injective (i₀ : I) :
    Function.Injective (wordPullback L I w b v hv D hD p k) :=
  (SpecialLinearLeviCoordinatePowerR8.pullback_injective L I w p i₀ k).comp
    (transformPullback_injective L I w b v hv D hD)

theorem wordPullback_universal :
    (toSpecial L I w (wordPullback L I w b v hv D hD p k)).val=
      SpecialLinearConjugateCoordinatesR7.conjugation I (SpecialRing L I w)
        (baseMatrix L I D _) (operation L I p k b _ v (universal L I w).val) := by
  rw [wordPullback,transformPullback_points,SpecialLinearLeviCoordinatePowerR8.pullback,
    toSpecial_fromSpecial]
  cases b <;> rfl

variable (e : Equiv.Perm I) (Y C : GeneralLinearGroup I L)
  (hC : Y*MatrixPermutationConjugationR3.permutationUnit L e*
    StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b C=
      C*D*MatrixPermutationConjugationR3.permutationUnit L v)

theorem lowerWord_underlying :
    (SpecialLinearLeviPrimeWordR8.lowerWord L I p k b e v Y C D hC w hD hv).hom.hom.left=
      Spec.map (CommRingCat.ofHom (wordPullback L I w b v hv D hD p k).toRingHom) := by
  let A : CommAlgCat L := CommAlgCat.of L (SpecialRing L I w)
  have hu : pointEquiv L I w A (𝟙 _)=universal L I w := by
    rw [pointEquiv_apply,coordinatePullback,Functor.FullyFaithful.preimage_id]
    rfl
  have he : (SpecialLinearLeviPrimeWordR8.lowerWord L I p k b e v Y C D hC w hD hv).hom.hom=
      (pointEquiv L I w A).symm
        (toSpecial L I w (wordPullback L I w b v hv D hD p k)) := by
    apply (pointEquiv L I w A).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    have h := SpecialLinearLeviPrimeWordR8.lowerWord_point L I p k b e v Y C D hC w hD hv A (𝟙 _)
    rw [Category.id_comp,hu] at h
    exact h.trans (wordPullback_universal L I w b v hv D hD p k).symm
  rw [he,pointEquiv_symm_underlying,fromSpecial_toSpecial]

theorem lowerWord_appTop_injective (i₀ : I) : Function.Injective
    (SpecialLinearLeviPrimeWordR8.lowerWord L I p k b e v Y C D hC w hD hv).hom.hom.left.appTop := by
  rw [lowerWord_underlying]
  exact AffineSchemeInjectiveImageR8.spec_appTop_injective _
    (wordPullback_injective L I w b v hv D hD p k i₀)

theorem lowerWord_ker (i₀ : I) :
    (SpecialLinearLeviPrimeWordR8.lowerWord L I p k b e v Y C D hC w hD hv).hom.hom.left.ker=⊥ :=
  AffineSchemeInjectiveImageR8.ker_eq_bot_of_appTop_injective _
    (lowerWord_appTop_injective L I w b v hv D hD p k e Y C hC i₀)

include hC hD hv in
theorem inclusion_image (i₀ : I) :
    ((SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y).hom.hom.left).ker=
    (SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C).hom.hom.left.ker := by
  rw [←SpecialLinearLeviPrimeWordR8.lowerWord_square L I p k b e v Y C D hC w hD hv]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (lowerWord_appTop_injective L I w b v hv D hD p k e Y C hC i₀)

end Feit.SpecialLinearLeviPrimeImageR8

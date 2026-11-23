import Feit.GeneralLinearCentralizerCoordinateR6

/-! A concrete determinant-localization presentation for the literal equal-weight
matrix centralizer. The polynomial variables are exactly its within-block entries;
the universal property is proved over every commutative base algebra. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerLocalizationR6
open GeneralLinearWeightCentralizerR6

universe u v z
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev Variables := {ij : I × I // w ij.1=w ij.2}
abbrev PolynomialRing := MvPolynomial (Variables I w) K

def genericMatrix : Matrix I I (PolynomialRing K I w) :=
  fun i j => if h : w i=w j then MvPolynomial.X ⟨(i,j),h⟩ else 0

abbrev CoordinateRing := Localization.Away (Matrix.det (genericMatrix K I w))

def entry (i j : I) : CoordinateRing K I w :=
  algebraMap (PolynomialRing K I w) (CoordinateRing K I w) (genericMatrix K I w i j)

theorem entry_ne (i j : I) (hij : w i≠w j) : entry K I w i j=0 := by
  simp [entry,genericMatrix,hij]

def universalMatrix : Matrix I I (CoordinateRing K I w) := fun i j => entry K I w i j

theorem universalMatrix_det : Matrix.det (universalMatrix K I w)=
    algebraMap (PolynomialRing K I w) (CoordinateRing K I w)
      (Matrix.det (genericMatrix K I w)) :=
  ((algebraMap (PolynomialRing K I w) (CoordinateRing K I w)).map_det
    (genericMatrix K I w)).symm

def universal : Matrix.GeneralLinearGroup I (CoordinateRing K I w) :=
  Matrix.GeneralLinearGroup.mk'' (universalMatrix K I w) (by
    rw [universalMatrix_det]
    exact IsLocalization.Away.algebraMap_isUnit (Matrix.det (genericMatrix K I w)))

theorem universal_apply (i j : I) : universal K I w i j=entry K I w i j := by
  simp [universal,universalMatrix]

def universalCentralizer : centralizer I w (CoordinateRing K I w) :=
  ⟨universal K I w,(mem_centralizer I w _ _).mpr (fun i j hij => by
    rw [universal_apply,entry_ne K I w i j hij])⟩

variable {A : Type v} [CommRing A] [Algebra K A]

def toCentralizer (f : CoordinateRing K I w →ₐ[K] A) : centralizer I w A :=
  GeneralLinearWeightCentralizerR6.map I w f.toRingHom (universalCentralizer K I w)

theorem toCentralizer_entry (f : CoordinateRing K I w →ₐ[K] A) (i j : I) :
    (toCentralizer K I w f).val i j=f (entry K I w i j) := by
  change f (universal K I w i j)=_
  rw [universal_apply]

def matrixEval (g : centralizer I w A) : PolynomialRing K I w →ₐ[K] A :=
  MvPolynomial.aeval (fun ij => g.val ij.val.1 ij.val.2)

theorem matrixEval_generic (g : centralizer I w A) (i j : I) :
    matrixEval K I w g (genericMatrix K I w i j)=g.val i j := by
  by_cases hij : w i=w j
  · simp [genericMatrix,hij,matrixEval]
  · simp only [genericMatrix,dif_neg hij,map_zero]
    exact ((mem_centralizer I w A g.val).mp g.property i j hij).symm

theorem matrixEval_det (g : centralizer I w A) :
    matrixEval K I w g (Matrix.det (genericMatrix K I w))=Matrix.det g.val.val := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  exact matrixEval_generic K I w g i j

def fromCentralizer (g : centralizer I w A) : CoordinateRing K I w →ₐ[K] A :=
  IsLocalization.Away.liftAlgHom (f := matrixEval K I w g)
    (Matrix.det (genericMatrix K I w)) (by
      rw [matrixEval_det]
      exact (Matrix.GeneralLinearGroup.det g.val).isUnit)

theorem fromCentralizer_entry (g : centralizer I w A) (i j : I) :
    fromCentralizer K I w g (entry K I w i j)=g.val i j := by
  simp only [fromCentralizer,entry,IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  exact matrixEval_generic K I w g i j

theorem toCentralizer_fromCentralizer (g : centralizer I w A) :
    toCentralizer K I w (fromCentralizer K I w g)=g := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [toCentralizer_entry,fromCentralizer_entry]

theorem fromCentralizer_toCentralizer (f : CoordinateRing K I w →ₐ[K] A) :
    fromCentralizer K I w (toCentralizer K I w f)=f := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Matrix.det (genericMatrix K I w)))
  apply MvPolynomial.algHom_ext
  intro ij
  have he : entry K I w ij.val.1 ij.val.2=
      algebraMap (PolynomialRing K I w) (CoordinateRing K I w) (MvPolynomial.X ij) := by
    simp [entry,genericMatrix,ij.property]
  change fromCentralizer K I w (toCentralizer K I w f)
      (algebraMap _ _ (MvPolynomial.X ij))=f (algebraMap _ _ (MvPolynomial.X ij))
  rw [← he,fromCentralizer_entry,toCentralizer_entry]

def coordinateEquiv : (CoordinateRing K I w →ₐ[K] A) ≃ centralizer I w A where
  toFun := toCentralizer K I w
  invFun := fromCentralizer K I w
  left_inv := fromCentralizer_toCentralizer K I w
  right_inv := toCentralizer_fromCentralizer K I w

variable {B : Type z} [CommRing B] [Algebra K B]

theorem toCentralizer_comp (f : CoordinateRing K I w →ₐ[K] A) (g : A →ₐ[K] B) :
    toCentralizer K I w (g.comp f)=
      GeneralLinearWeightCentralizerR6.map I w g.toRingHom (toCentralizer K I w f) := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (g.comp f) (universal K I w i j)=g (f (universal K I w i j))
  rfl

theorem generic_determinant_ne_zero [Nontrivial K] :
    Matrix.det (genericMatrix K I w)≠0 := by
  intro h
  have he := matrixEval_det K I w (1 : centralizer I w K)
  rw [h,map_zero] at he
  simp at he

instance coordinateDomain [IsDomain K] : IsDomain (CoordinateRing K I w) :=
  Localization.Away.isDomain (generic_determinant_ne_zero K I w)

end Feit.GeneralLinearCentralizerLocalizationR6

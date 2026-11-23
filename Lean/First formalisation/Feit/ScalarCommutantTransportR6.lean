import Feit.MatrixPermutationConjugationR3
import Feit.GeneralLinearWeightCentralizerR6

/-! Scalar matrix commutants are preserved by the exact inverse conjugation
and inverse finite-index reindexing used in the rational matrix pullbacks.
The matrix coordinate square and scalar preservation are proved from the
actual maps; no arbitrary conjugation-square premise is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.ScalarCommutantTransportR6
open Matrix

variable (L : Type*) [Field L]
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem unit_left_cancel (h : GeneralLinearGroup J L) (A : Matrix J J L) :
    h.val*((h⁻¹).val*A)=A := by
  rw [← mul_assoc,h.mul_inv,one_mul]

private theorem inv_left_cancel (h : GeneralLinearGroup J L) (A : Matrix J J L) :
    (h⁻¹).val*(h.val*A)=A := by
  rw [← mul_assoc,h.inv_mul,one_mul]

def conjugation (h : GeneralLinearGroup J L) : Matrix J J L ≃+* Matrix J J L where
  toFun A := h.val*A*(h⁻¹).val
  invFun A := (h⁻¹).val*A*h.val
  left_inv A := by
    simp only [mul_assoc,inv_left_cancel,h.inv_mul,mul_one]
  right_inv A := by
    simp only [mul_assoc,unit_left_cancel,h.mul_inv,mul_one]
  map_mul' A B := by
    simp only [mul_assoc,inv_left_cancel]
  map_add' A B := by simp only [mul_add,add_mul]

theorem conjugation_apply (h : GeneralLinearGroup J L) (A : Matrix J J L) :
    conjugation L h A=h.val*A*(h⁻¹).val := rfl

theorem conjugation_scalar (h : GeneralLinearGroup J L) (c : L) :
    conjugation L h (Matrix.scalar J c)=Matrix.scalar J c := by
  rw [conjugation_apply,← (Matrix.scalar_commute c (fun x => Commute.all c x) h.val).eq,
    mul_assoc,h.mul_inv,mul_one]

theorem reindex_scalar (e : I ≃ J) (c : L) :
    Matrix.reindexRingEquiv L e (Matrix.scalar I c)=Matrix.scalar J c := by
  ext i j
  change (Matrix.scalar I c) (e.symm i) (e.symm j)=(Matrix.scalar J c) i j
  by_cases hij : i=j
  · subst j; simp
  · have he : e.symm i≠e.symm j := fun hh => hij (e.symm.injective hh)
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ he]

def coordinates (e : I ≃ J) (h : GeneralLinearGroup J L) :
    Matrix I I L ≃+* Matrix J J L :=
  (Matrix.reindexRingEquiv L e).trans (conjugation L h)

theorem coordinates_apply (e : I ≃ J) (h : GeneralLinearGroup J L) (A : Matrix I I L) :
    coordinates L e h A=h.val*(Matrix.reindexRingEquiv L e A)*(h⁻¹).val := rfl

theorem coordinates_scalar (e : I ≃ J) (h : GeneralLinearGroup J L) (c : L) :
    coordinates L e h (Matrix.scalar I c)=Matrix.scalar J c := by
  change conjugation L h (Matrix.reindexRingEquiv L e (Matrix.scalar I c))=_
  rw [reindex_scalar,conjugation_scalar]

variable {G : Type*} [Group G]

def pullback (e : I ≃ J) (h : GeneralLinearGroup J L)
    (r : G →* GeneralLinearGroup J L) : G →* GeneralLinearGroup I L :=
  (Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv).symm.toMonoidHom.comp
    ((MulAut.conj h).symm.toMonoidHom.comp r)

theorem pullback_apply (e : I ≃ J) (h : GeneralLinearGroup J L)
    (r : G →* GeneralLinearGroup J L) (g : G) :
    pullback L e h r g=(Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv).symm
      (h⁻¹*r g*h) := rfl

theorem coordinates_pullback (e : I ≃ J) (h : GeneralLinearGroup J L)
    (r : G →* GeneralLinearGroup J L) (g : G) :
    coordinates L e h (pullback L e h r g).val=(r g).val := by
  rw [coordinates_apply]
  have he : Matrix.reindexRingEquiv L e (pullback L e h r g).val=(h⁻¹*r g*h).val := by
    exact congrArg Units.val ((Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv).apply_symm_apply
      (h⁻¹*r g*h))
  rw [he]
  simp only [Units.val_mul,mul_assoc,unit_left_cancel,h.mul_inv,mul_one]

theorem scalar_commutant_pullback (e : I ≃ J) (h : GeneralLinearGroup J L)
    (r : G →* GeneralLinearGroup J L)
    (hcomm : ∀A : Matrix J J L,(∀g:G,A*(r g).val=(r g).val*A) →
      ∃c:L,A=Matrix.scalar J c) :
    ∀A : Matrix I I L,(∀g:G,A*(pullback L e h r g).val=(pullback L e h r g).val*A) →
      ∃c:L,A=Matrix.scalar I c := by
  intro A hA
  have hc : ∀g:G,coordinates L e h A*(r g).val=(r g).val*coordinates L e h A := by
    intro g
    have he := congrArg (coordinates L e h) (hA g)
    simpa only [map_mul,coordinates_pullback] using he
  obtain ⟨c,hc⟩ := hcomm (coordinates L e h A) hc
  refine ⟨c,(coordinates L e h).injective ?_⟩
  rw [coordinates_scalar]
  exact hc

end Feit.ScalarCommutantTransportR6

import Feit.GeneralLinearCentralizerCoordinateR6
import Feit.GeneralLinearCentralizerDeterminantR6

/-! The determinant-one equation in the actual GL centralizer coordinate ring
represents the literal special-linear Laurent centralizer on all commutative
base algebras. Both coordinate maps retain the original matrix entries. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCentralizerCoordinateR6
open GeneralLinearCentralizerCoordinateR6 GeneralLinearWeightCentralizerR6
open SpecialLinearWeightBlocksR6 GeneralLinearCentralizerDeterminantR6

universe u v z
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def determinantCoordinate : CentralizerRing K I w :=
  Matrix.det (toCentralizer K I w (AlgHom.id K (CentralizerRing K I w))).val.val

def determinantIdeal : Ideal (CentralizerRing K I w) :=
  Ideal.span {determinantCoordinate K I w-1}

abbrev SpecialRing := CentralizerRing K I w ⧸ determinantIdeal K I w

def specialQuotient : CentralizerRing K I w →ₐ[K] SpecialRing K I w :=
  Ideal.Quotient.mkₐ K (determinantIdeal K I w)

theorem specialQuotient_determinant :
    specialQuotient K I w (determinantCoordinate K I w)=1 := by
  have h : specialQuotient K I w (determinantCoordinate K I w-1)=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_sub,map_one,sub_eq_zero] using h

variable {A : Type v} [CommRing A] [Algebra K A]

theorem toCentralizer_determinant (f : CentralizerRing K I w →ₐ[K] A) :
    Matrix.det (toCentralizer K I w f).val.val=f (determinantCoordinate K I w) := by
  rw [determinantCoordinate,AlgHom.map_det]
  congr 1

theorem fromCentralizer_determinant (g : centralizer I w A) :
    fromCentralizer K I w g (determinantCoordinate K I w)=Matrix.det g.val.val := by
  have h := toCentralizer_determinant K I w (fromCentralizer K I w g)
  rw [toCentralizer_fromCentralizer] at h
  exact h.symm

def toSpecial (f : SpecialRing K I w →ₐ[K] A) : specialCentralizer I w A :=
  let g := toCentralizer K I w (f.comp (specialQuotient K I w))
  ⟨⟨g.val.val,by
      change Matrix.det (toCentralizer K I w (f.comp (specialQuotient K I w))).val.val=1
      rw [toCentralizer_determinant,AlgHom.comp_apply,specialQuotient_determinant,map_one]⟩,by
    change Matrix.SpecialLinearGroup.toGL _∈centralizer I w A
    have he : Matrix.SpecialLinearGroup.toGL (⟨g.val.val,by
      change Matrix.det (toCentralizer K I w (f.comp (specialQuotient K I w))).val.val=1
      rw [toCentralizer_determinant,AlgHom.comp_apply,specialQuotient_determinant,map_one]⟩:
        Matrix.SpecialLinearGroup I A)=g.val := Units.ext rfl
    rw [he]
    exact g.property⟩

theorem toSpecial_toGL (f : SpecialRing K I w →ₐ[K] A) :
    Matrix.SpecialLinearGroup.toGL (toSpecial K I w f).val=
      (toCentralizer K I w (f.comp (specialQuotient K I w))).val := Units.ext rfl

theorem toSpecial_entry (f : SpecialRing K I w →ₐ[K] A) (i j : I) :
    (toSpecial K I w f).val.val i j=
      f (specialQuotient K I w (quotientMap K I w
        (GeneralLinearCoordinateAlgebraR6.entry K I i j))) :=
  toCentralizer_entry K I w (f.comp (specialQuotient K I w)) i j

theorem determinantIdeal_le_ker (g : specialCentralizer I w A) :
    determinantIdeal K I w ≤ RingHom.ker
      (fromCentralizer K I w (specialInclusion I w A g)).toRingHom := by
  apply Ideal.span_le.mpr
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  change fromCentralizer K I w (specialInclusion I w A g)
    (determinantCoordinate K I w-1)=0
  rw [map_sub,map_one,fromCentralizer_determinant]
  exact sub_eq_zero.mpr g.val.property

def fromSpecial (g : specialCentralizer I w A) : SpecialRing K I w →ₐ[K] A :=
  Ideal.Quotient.liftₐ (determinantIdeal K I w)
    (fromCentralizer K I w (specialInclusion I w A g))
    (fun _ ha => determinantIdeal_le_ker K I w g ha)

theorem fromSpecial_comp (g : specialCentralizer I w A) :
    (fromSpecial K I w g).comp (specialQuotient K I w)=
      fromCentralizer K I w (specialInclusion I w A g) :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem fromSpecial_entry (g : specialCentralizer I w A) (i j : I) :
    fromSpecial K I w g (specialQuotient K I w (quotientMap K I w
      (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=g.val.val i j := by
  change ((fromSpecial K I w g).comp (specialQuotient K I w))
    (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j))=_
  rw [fromSpecial_comp,fromCentralizer_entry]
  rfl

theorem toSpecial_fromSpecial (g : specialCentralizer I w A) :
    toSpecial K I w (fromSpecial K I w g)=g := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [toSpecial_entry,fromSpecial_entry]

theorem fromSpecial_toSpecial (f : SpecialRing K I w →ₐ[K] A) :
    fromSpecial K I w (toSpecial K I w f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromSpecial K I w (toSpecial K I w f)).comp (specialQuotient K I w)=
    f.comp (specialQuotient K I w)
  rw [fromSpecial_comp]
  apply (coordinateEquiv K I w).injective
  change toCentralizer K I w
    (fromCentralizer K I w (specialInclusion I w A (toSpecial K I w f)))=_
  rw [toCentralizer_fromCentralizer]
  apply Subtype.ext
  exact toSpecial_toGL K I w f

def coordinateEquiv : (SpecialRing K I w →ₐ[K] A) ≃ specialCentralizer I w A where
  toFun := toSpecial K I w
  invFun := fromSpecial K I w
  left_inv := fromSpecial_toSpecial K I w
  right_inv := toSpecial_fromSpecial K I w

variable {B : Type z} [CommRing B] [Algebra K B]

theorem toSpecial_comp (f : SpecialRing K I w →ₐ[K] A) (g : A →ₐ[K] B) :
    toSpecial K I w (g.comp f)=specialMap I w g.toRingHom (toSpecial K I w f) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change (g.comp f) (specialQuotient K I w (quotientMap K I w
    (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
      g ((toSpecial K I w f).val.val i j)
  rw [toSpecial_entry]
  rfl

end Feit.SpecialLinearCentralizerCoordinateR6

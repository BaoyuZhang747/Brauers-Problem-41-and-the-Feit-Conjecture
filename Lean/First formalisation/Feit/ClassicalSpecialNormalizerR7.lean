import Feit.ScalarSaturationNormalizerR7
import Feit.ClassicalBlockRationalDLInterfaceR7
import Feit.SpecialLinearWeightBlocksR6

/-! Literal normalization of the determinant-one block subgroup over every
algebra is equivalent to the existing full-GL-block normalizer condition.
The converse is proved by scalar saturation, not finite-point density. -/

noncomputable section
namespace Feit.ClassicalSpecialNormalizerR7
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (g : rationalGroup F L D false)

def detOneNormalizes : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra L A] (x : GeneralLinearGroup (Fin D.n) A),
    GeneralLinearGroup.det x=1 →
    (x∈centralizer (Fin D.n) D.weight A ↔
      GeneralLinearGroup.map (algebraMap L A) g.val*x*
        (GeneralLinearGroup.map (algebraMap L A) g.val)⁻¹∈centralizer (Fin D.n) D.weight A)

theorem algebraicallyNormalizes_iff_detOne :
    algebraicallyNormalizes (F:=F) (L:=L) D g ↔ detOneNormalizes F L D g := by
  constructor
  · intro h A _ _ x _
    exact h A x
  · intro h A _ _ x
    by_cases hA : (0:A)=1
    · haveI : Subsingleton A := subsingleton_of_zero_eq_one hA
      constructor <;> intro _ <;> apply (mem_centralizer _ _ _ _).mpr <;>
        intro i j hij <;> exact Subsingleton.elim _ _
    · letI : Nontrivial A := ⟨⟨0,1,hA⟩⟩
      apply ScalarSaturationNormalizerR7.normalizer_of_det_one (Fin D.n) D.weight A
        (by simpa only [Fintype.card_fin] using D.positive)
        (GeneralLinearGroup.map (algebraMap L A) g.val) ?_ x
      intro B _ f y hy
      letI : Algebra L B := (f.comp (algebraMap L A)).toAlgebra
      have hb := h B y hy
      change y∈centralizer (Fin D.n) D.weight B ↔
        GeneralLinearGroup.map (f.comp (algebraMap L A)) g.val*y*
          (GeneralLinearGroup.map (f.comp (algebraMap L A)) g.val)⁻¹∈
            centralizer (Fin D.n) D.weight B at hb
      have hm : GeneralLinearGroup.map (f.comp (algebraMap L A)) g.val=
          GeneralLinearGroup.map f (GeneralLinearGroup.map (algebraMap L A) g.val) := Units.ext rfl
      simpa only [hm] using hb

def specialImage (A : Type) [CommRing A] [Algebra L A] : SpecialLinearGroup (Fin D.n) A :=
  ⟨(GeneralLinearGroup.map (algebraMap L A) g.val).val,by
    have hg : GeneralLinearGroup.det g.val=1 := g.property.1
    have hd : GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap L A) g.val)=1 := by
      rw [GeneralLinearGroup.map_det,hg,map_one]
    exact congrArg Units.val hd⟩

theorem specialImage_toGL (A : Type) [CommRing A] [Algebra L A] :
    SpecialLinearGroup.toGL (specialImage F L D g A)=
      GeneralLinearGroup.map (algebraMap L A) g.val := Units.ext rfl

def specialNormalizes : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra L A] (x : SpecialLinearGroup (Fin D.n) A),
    x∈specialCentralizer (Fin D.n) D.weight A ↔
      specialImage F L D g A*x*(specialImage F L D g A)⁻¹∈specialCentralizer (Fin D.n) D.weight A

theorem specialNormalizes_iff_detOne :
    specialNormalizes F L D g ↔ detOneNormalizes F L D g := by
  constructor
  · intro h A _ _ x hx
    let y : SpecialLinearGroup (Fin D.n) A := ⟨x.val,congrArg Units.val hx⟩
    have hy : SpecialLinearGroup.toGL y=x := Units.ext rfl
    have hb := h A y
    change SpecialLinearGroup.toGL y∈centralizer (Fin D.n) D.weight A ↔
      SpecialLinearGroup.toGL (specialImage F L D g A*y*(specialImage F L D g A)⁻¹)∈
        centralizer (Fin D.n) D.weight A at hb
    simpa only [map_mul,map_inv,specialImage_toGL,hy] using hb
  · intro h A _ _ x
    have hb := h A (SpecialLinearGroup.toGL x) (Units.ext x.property)
    change SpecialLinearGroup.toGL x∈centralizer (Fin D.n) D.weight A ↔
      SpecialLinearGroup.toGL (specialImage F L D g A*x*(specialImage F L D g A)⁻¹)∈
        centralizer (Fin D.n) D.weight A
    simpa only [map_mul,map_inv,specialImage_toGL] using hb

theorem specialNormalizes_iff :
    specialNormalizes F L D g ↔ algebraicallyNormalizes (F:=F) (L:=L) D g :=
  (specialNormalizes_iff_detOne F L D g).trans (algebraicallyNormalizes_iff_detOne F L D g).symm

end Feit.ClassicalSpecialNormalizerR7

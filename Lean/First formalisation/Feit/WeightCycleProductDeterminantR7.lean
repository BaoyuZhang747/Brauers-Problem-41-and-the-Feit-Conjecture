import Feit.WeightCycleProductCoordinatesR7
import Feit.GeneralLinearCentralizerDeterminantR6

/-! The determinant and its original special-linear kernel in the actual
global cycle coordinates. This only regroups the already proved block
determinant formula; no fixed-determinant lift or Lang premise is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.WeightCycleProductDeterminantR7
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open WeightCycleProductCoordinatesR7 WeightFiberCycleR6 WeightFiberCycleActionR6
open GeneralLinearCentralizerDeterminantR6 SpecialLinearWeightBlocksR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
  (L : Type*) [Field L]

local instance orbitFintype : Fintype (Orbits I w e he) := Fintype.ofFinite _

def productDet : CycleFactors I w e he L →* Lˣ where
  toFun B := ∏ o, ∏ i, GeneralLinearGroup.det (B o i)
  map_one' := by simp
  map_mul' B C := by simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

theorem productDet_apply (B : CycleFactors I w e he L) :
    productDet I w e he L B=∏ o, ∏ i, GeneralLinearGroup.det (B o i) := rfl

theorem determinant_centralizerEquiv (g : centralizer I w L) :
    GeneralLinearGroup.det g.val=productDet I w e he L
      (WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L g) := by
  rw [GeneralLinearBlockDeterminantR6.determinant_centralizerEquiv,
    GeneralLinearBlockDeterminantR6.productDet_apply,productDet_apply]
  rw [← Equiv.prod_comp (WeightCycleProductCoordinatesR7.indexEquiv I w e he),Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro o ho
  apply Finset.prod_congr rfl
  intro i hi
  apply Units.ext
  exact (Matrix.det_reindex_self (powerFiberEquiv I w e he
    (representative I w e he o) i.val).symm
      (GeneralLinearWeightBlocksR6.centralizerEquiv I w L g
        (WeightCycleProductCoordinatesR7.indexEquiv I w e he ⟨o,i⟩)).val).symm

theorem determinant_assemble (B : CycleFactors I w e he L) :
    GeneralLinearGroup.det ((WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).symm B).val=
      productDet I w e he L B := by
  have h := determinant_centralizerEquiv I w e he L
    ((WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).symm B)
  rwa [MulEquiv.apply_symm_apply] at h

abbrev SpecialCycleFactors := (productDet I w e he L).ker

/-- Restriction of the same actual SL inclusion followed by cycle coordinates. -/
def specialHom : specialCentralizer I w L →* SpecialCycleFactors I w e he L where
  toFun g := ⟨WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
    (specialInclusion I w L g),by
      change productDet I w e he L
        (WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
          (specialInclusion I w L g))=1
      rw [← determinant_centralizerEquiv]
      exact Units.ext g.val.property⟩
  map_one' := by
    apply Subtype.ext
    change WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
      (specialInclusion I w L 1)=1
    simp only [map_one]
  map_mul' g h := by
    apply Subtype.ext
    change WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
      (specialInclusion I w L (g*h))=
        WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L (specialInclusion I w L g)*
          WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L (specialInclusion I w L h)
    simp only [map_mul]

theorem specialHom_bijective : Function.Bijective (specialHom I w e he L) := by
  constructor
  · intro g h hgh
    apply specialInclusion_injective I w L
    apply (WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).injective
    exact congrArg Subtype.val hgh
  · intro B
    let g := (WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).symm B.val
    have hg : g∈(determinant I w L).ker := by
      change GeneralLinearGroup.det g.val=1
      exact (determinant_assemble I w e he L B.val).trans B.property
    rw [determinant_ker] at hg
    obtain ⟨s,hs⟩ := hg
    refine ⟨s,Subtype.ext ?_⟩
    change WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
      (specialInclusion I w L s)=B.val
    rw [hs]
    exact (WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).apply_symm_apply B.val

def specialEquiv : specialCentralizer I w L ≃* SpecialCycleFactors I w e he L :=
  MulEquiv.ofBijective (specialHom I w e he L) (specialHom_bijective I w e he L)

theorem specialEquiv_val (g : specialCentralizer I w L) :
    (specialEquiv I w e he L g).val=
      WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
        (specialInclusion I w L g) := rfl

theorem specialEquiv_entry (g : specialCentralizer I w L) (o : Orbits I w e he)
    (i : Fin (length I w e he o)) (x y : Fiber w (representative I w e he o)) :
    ((specialEquiv I w e he L g).val o i).val x y=
      g.val.val ((e^i.val) x.val) ((e^i.val) y.val) := rfl

theorem specialEquiv_symm_toGL (B : SpecialCycleFactors I w e he L) :
    SpecialLinearGroup.toGL ((specialEquiv I w e he L).symm B).val=
      ((WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).symm B.val).val := by
  have h := congrArg Subtype.val ((specialEquiv I w e he L).apply_symm_apply B)
  change WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L
    (specialInclusion I w L ((specialEquiv I w e he L).symm B))=B.val at h
  have hg := congrArg (WeightCycleProductCoordinatesR7.centralizerEquiv I w e he L).symm h
  rw [MulEquiv.symm_apply_apply] at hg
  exact congrArg Subtype.val hg

end Feit.WeightCycleProductDeterminantR7

import Feit.StandardLinearGraphPresentArithmeticR7

/-! The literal field projection on the actual SL outer quotient. Its kernel
is exactly pure graph, and the image of the actual character stabilizer is
exactly the fieldImage used in the proved arithmetic. The first-isomorphism
map gives the actual E/graph field-image identification, not a cardinal proxy. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearOuterFieldProjectionR7
open Matrix StandardLinearAutomorphismsR3 StandardLinearStabilizerImageR7
open StandardLinearGraphFieldOuterR7 StandardLinearGraphPresentArithmeticR7

variable (F I : Type) [Field F] [Finite F] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]
  (hn : 3≤Fintype.card I)

def fieldProjection : Outer F I →* (F ≃ₐ[ZMod p] F) :=
  (MonoidHom.snd (Multiplicative (ZMod 2)) (F ≃ₐ[ZMod p] F)).comp
    (outerEquiv F I p hKL hn).symm.toMonoidHom

theorem fieldProjection_coefficients (tau : F ≃ₐ[ZMod p] F) :
    fieldProjection F I p hKL hn (projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv))=tau := by
  have he : outerEquiv F I p hKL hn (1,tau)=
    projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv) := outerHom_field F I p tau
  rw [←he]
  change ((outerEquiv F I p hKL hn).symm (outerEquiv F I p hKL hn (1,tau))).2=tau
  rw [MulEquiv.symm_apply_apply]

theorem fieldProjection_graph : fieldProjection F I p hKL hn (projection F I (graph F I))=1 := by
  have he : outerEquiv F I p hKL hn (Multiplicative.ofAdd (1:ZMod 2),1)=
    projection F I (graph F I) := outerHom_graph F I p
  rw [←he]
  change ((outerEquiv F I p hKL hn).symm
    (outerEquiv F I p hKL hn (Multiplicative.ofAdd (1:ZMod 2),1))).2=1
  rw [MulEquiv.symm_apply_apply]

theorem fieldProjection_surjective : Function.Surjective (fieldProjection F I p hKL hn) :=
  fun tau => ⟨projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv),
    fieldProjection_coefficients F I p hKL hn tau⟩

theorem fieldProjection_kernel : (fieldProjection F I p hKL hn).ker=
    Subgroup.zpowers (projection F I (graph F I)) := by
  apply le_antisymm
  · intro x hx
    let e := outerEquiv F I p hKL hn
    have hs : (e.symm x).2=1 := hx
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases (e.symm x).1 with ha | ha
    · have hh : e.symm x=1 := Prod.ext ha hs
      have hx1 : x=1 := by
        calc x=e (e.symm x) := (e.apply_symm_apply x).symm
             _=1 := by rw [hh,map_one]
      rw [hx1]
      exact Subgroup.one_mem _
    · have hh : e.symm x=(Multiplicative.ofAdd (1:ZMod 2),1) := Prod.ext ha hs
      have hxg : x=projection F I (graph F I) := by
        calc x=e (e.symm x) := (e.apply_symm_apply x).symm
             _=e (Multiplicative.ofAdd (1:ZMod 2),1) := congrArg e hh
             _=_ := outerHom_graph F I p
      rw [hxg]
      exact Subgroup.mem_zpowers _
  · exact Subgroup.zpowers_le.mpr (fieldProjection_graph F I p hKL hn)

theorem stabilizer_image (chi : Irr (SpecialLinearGroup I F)) :
    (image F I chi).map (fieldProjection F I p hKL hn)=fieldImage F I p hKL hn chi := by
  let e := outerEquiv F I p hKL hn
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨e.symm x,?_,rfl⟩
    change e (e.symm x)∈image F I chi
    rw [e.apply_symm_apply]
    exact hx
  · rintro ⟨x,hx,he⟩
    refine ⟨e x,hx,?_⟩
    change (e.symm (e x)).2=y
    rw [e.symm_apply_apply]
    exact he

def restrictedField (chi : Irr (SpecialLinearGroup I F)) : image F I chi →* (F ≃ₐ[ZMod p] F) :=
  (fieldProjection F I p hKL hn).comp (image F I chi).subtype

theorem restrictedField_range (chi : Irr (SpecialLinearGroup I F)) :
    (restrictedField F I p hKL hn chi).range=fieldImage F I p hKL hn chi := by
  rw [restrictedField,MonoidHom.range_comp,Subgroup.range_subtype,stabilizer_image]

theorem restrictedField_kernel (chi : Irr (SpecialLinearGroup I F))
    (hgraph : projection F I (graph F I)∈image F I chi) :
    (restrictedField F I p hKL hn chi).ker=
      Subgroup.zpowers (⟨projection F I (graph F I),hgraph⟩ : image F I chi) := by
  apply le_antisymm
  · intro x hx
    have hm : x.val∈(fieldProjection F I p hKL hn).ker := hx
    rw [fieldProjection_kernel] at hm
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact Subgroup.mem_zpowers_iff.mpr ⟨z,Subtype.ext hz⟩
  · apply Subgroup.zpowers_le.mpr
    exact fieldProjection_graph F I p hKL hn

def quotientEquivFieldImage (chi : Irr (SpecialLinearGroup I F)) :
    (image F I chi ⧸ (restrictedField F I p hKL hn chi).ker) ≃*
      fieldImage F I p hKL hn chi :=
  (QuotientGroup.quotientKerEquivRange (restrictedField F I p hKL hn chi)).trans
    (MulEquiv.subgroupCongr (restrictedField_range F I p hKL hn chi))

end Feit.StandardLinearOuterFieldProjectionR7

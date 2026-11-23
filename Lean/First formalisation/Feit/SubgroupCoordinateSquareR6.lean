import Feit.LangFixedTransporterR3

/-! Literal subgroup image/comap and automorphism transport through an
actual commuting group-equivalence square. No preservation, rationality,
properness or Levi classification conclusion is supplied as a record. -/

namespace Feit.SubgroupCoordinateSquareR6
variable {A B A0 B0 : Type*} [Group A] [Group B] [Group A0] [Group B0]
  (e : A ≃* B) (U : Subgroup A)

theorem mem_image (y : B) : y∈U.map e.toMonoidHom ↔ e.symm y∈U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change e.symm (e x)∈U
    rw [MulEquiv.symm_apply_apply]
    exact hx
  · intro hy
    exact ⟨e.symm y,hy,e.apply_symm_apply y⟩

theorem image_comap (f : A0 ≃* B0) (i : A0 →* A) (j : B0 →* B)
    (hsquare : ∀ x,e (i x)=j (f x)) :
    (U.comap i).map f.toMonoidHom=(U.map e.toMonoidHom).comap j := by
  ext y
  rw [mem_image]
  change i (f.symm y)∈U ↔ j y∈U.map e.toMonoidHom
  rw [mem_image]
  have hs : e (i (f.symm y))=j y := by
    rw [hsquare,MulEquiv.apply_symm_apply]
  rw [← hs,MulEquiv.symm_apply_apply]

theorem image_automorphism_mem (a : MulAut A) (hU : ∀x,a x∈U ↔ x∈U) (y : B) :
    MulAut.congr e a y∈U.map e.toMonoidHom ↔ y∈U.map e.toMonoidHom := by
  rw [mem_image,mem_image]
  change e.symm (e (a (e.symm y)))∈U ↔ e.symm y∈U
  rw [MulEquiv.symm_apply_apply]
  exact hU (e.symm y)

end Feit.SubgroupCoordinateSquareR6

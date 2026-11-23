import Feit.ConductorWidthCode
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The represented-code meaning of the manuscript's critical-number
sentence. Coordinate maps are actual linear forms on the given code;
full support is exactly avoidance by the actual annihilator. The two
minima agree by finite-dimensional annihilator duality. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Code

variable {I : Type*} [Fintype I] (B : Submodule F₂ (I → F₂))

def coordinateForm (i : I) : Module.Dual F₂ B :=
  (LinearMap.proj i).comp B.subtype

theorem coordinateForm_ne_zero_iff (i : I) :
    coordinateForm B i ≠ 0 ↔ ∃ b : B, (b : I → F₂) i ≠ 0 := by
  constructor
  · intro hn
    by_contra! hz
    exact hn (LinearMap.ext hz)
  · rintro ⟨b, hb⟩ he
    exact hb (congrArg (fun f : Module.Dual F₂ B => f b) he)

theorem fullSupport_iff_coordinateForms_ne_zero :
    FullSupport B ↔ ∀ i, coordinateForm B i ≠ 0 := by
  simp only [FullSupport, coordinateForm_ne_zero_iff]

theorem image_fullSupport_iff_annihilator_avoids (D : Submodule F₂ B) :
    FullSupport (D.map B.subtype) ↔ ∀ i, coordinateForm B i ∉ D.dualAnnihilator := by
  constructor
  · intro h i hi
    obtain ⟨b, hb⟩ := h i
    obtain ⟨x, hx, he⟩ := b.property
    have hz := (Submodule.mem_dualAnnihilator (coordinateForm B i)).mp hi x hx
    exact hb ((congrFun he i).symm.trans hz)
  · intro h i
    by_contra! hz
    apply h i
    apply (Submodule.mem_dualAnnihilator (coordinateForm B i)).mpr
    intro x hx
    exact hz ⟨B.subtype x, ⟨x, hx, rfl⟩⟩

def dualCodimension (W : Submodule F₂ (Module.Dual F₂ B)) : ℕ :=
  Module.finrank F₂ (Module.Dual F₂ B) - Module.finrank F₂ W

def dualAvoidingDimension : ℕ :=
  sInf {n : ℕ | ∃ W : Submodule F₂ (Module.Dual F₂ B),
    (∀ i, coordinateForm B i ∉ W) ∧ dualCodimension B W = n}

theorem dualCodimension_annihilator (D : Submodule F₂ B) :
    dualCodimension B D.dualAnnihilator = Module.finrank F₂ D := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  unfold dualCodimension
  rw [Subspace.dual_finrank_eq]
  omega

theorem finrank_coannihilator (W : Submodule F₂ (Module.Dual F₂ B)) :
    Module.finrank F₂ W.dualCoannihilator = dualCodimension B W := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  unfold dualCodimension
  rw [Subspace.dual_finrank_eq]
  omega

theorem finrank_map_code_subtype (D : Submodule F₂ B) :
    Module.finrank F₂ (D.map B.subtype) = Module.finrank F₂ D :=
  (Submodule.equivMapOfInjective B.subtype B.subtype_injective D).finrank_eq.symm

theorem coveringDimension_eq_dualAvoidingDimension :
    coveringDimension B = dualAvoidingDimension B := by
  unfold coveringDimension dualAvoidingDimension
  congr 1
  ext n
  constructor
  · rintro ⟨E, hEB, hfull, hn⟩
    let D : Submodule F₂ B := E.comap B.subtype
    have hmap : D.map B.subtype = E :=
      Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using hEB)
    have hfullD : FullSupport (D.map B.subtype) := hmap.symm ▸ hfull
    refine ⟨D.dualAnnihilator, (image_fullSupport_iff_annihilator_avoids B D).mp hfullD, ?_⟩
    rw [dualCodimension_annihilator]
    calc
      Module.finrank F₂ D = Module.finrank F₂ (D.map B.subtype) :=
        (finrank_map_code_subtype B D).symm
      _ = Module.finrank F₂ E := by rw [hmap]
      _ = n := hn
  · rintro ⟨W, hW, hn⟩
    let D : Submodule F₂ B := W.dualCoannihilator
    refine ⟨D.map B.subtype, ?_, ?_, ?_⟩
    · rintro x ⟨b, hb, rfl⟩
      exact b.property
    · apply (image_fullSupport_iff_annihilator_avoids B D).mpr
      simpa only [D, Subspace.dualCoannihilator_dualAnnihilator_eq] using hW
    · rw [finrank_map_code_subtype]
      exact (finrank_coannihilator B W).trans hn

end Feit.ConductorWidth.Code

import Feit.SplitUnitaryProductRingR7

/-! Naturality of the actual split unitary carrier for every commutative
ring homomorphism. The underlying map applies f to both original entries;
no reducedness, field, or invertibility of f is required. -/

noncomputable section
namespace Feit.SplitUnitaryNaturalityR7
open Matrix SplitUnitaryProductRingR7
open GeneralLinearCorrectedGraphR6 (inverseTranspose)

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)

theorem inverseTranspose_natural (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f (inverseTranspose I A g)=
      inverseTranspose I B (GeneralLinearGroup.map f g) := by
  apply Units.ext
  rfl

theorem embedding_natural (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map (f.prodMap f) (embedding I A g)=
      embedding I B (GeneralLinearGroup.map f g) := by
  apply Units.ext
  rfl

theorem map_mem (g : unitary I A) :
    GeneralLinearGroup.map (f.prodMap f) g.val ∈ unitary I B := by
  rw [mem_unitary_iff_snd]
  change GeneralLinearGroup.map f (split I A g.val).2=
    inverseTranspose I B (GeneralLinearGroup.map f (split I A g.val).1)
  rw [(mem_unitary_iff_snd I A g.val).mp g.property,inverseTranspose_natural]

def map : unitary I A →* unitary I B where
  toFun g := ⟨GeneralLinearGroup.map (f.prodMap f) g.val,map_mem I A B f g⟩
  map_one' := Subtype.ext (map_one (GeneralLinearGroup.map (f.prodMap f)))
  map_mul' g h := Subtype.ext (map_mul (GeneralLinearGroup.map (f.prodMap f)) g.val h.val)

theorem map_val (g : unitary I A) :
    (map I A B f g).val=GeneralLinearGroup.map (f.prodMap f) g.val := rfl

theorem map_entry (g : unitary I A) (i j : I) :
    (map I A B f g).val.val i j=(f (g.val.val i j).1,f (g.val.val i j).2) := rfl

theorem equiv_natural (g : unitary I A) :
    equiv I B (map I A B f g)=GeneralLinearGroup.map f (equiv I A g) := rfl

theorem equiv_symm_natural (g : GeneralLinearGroup I A) :
    map I A B f ((equiv I A).symm g)=
      (equiv I B).symm (GeneralLinearGroup.map f g) := by
  apply (equiv I B).injective
  rw [equiv_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

theorem map_id (g : unitary I A) : map I A A (RingHom.id A) g=g := by
  apply (equiv I A).injective
  rw [equiv_natural]
  rfl

theorem map_comp (C : Type*) [CommRing C] (h : B →+* C) (g : unitary I A) :
    map I B C h (map I A B f g)=map I A C (h.comp f) g := by
  apply (equiv I C).injective
  rw [equiv_natural,equiv_natural,equiv_natural]
  rfl

end Feit.SplitUnitaryNaturalityR7

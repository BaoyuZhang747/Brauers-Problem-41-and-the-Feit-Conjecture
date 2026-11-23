import Feit.TypeADiagonalFrobeniusR8

/-! The actual signed Frobenius maps on the roots and coroots of the
constructed type-A block datum. Equality-weight preservation supplies the
literal root permutation; no isogeny or root compatibility is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeARootFrobeniusR8
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : Equiv.Perm I) (Q : ℤ)

theorem coordinate_single (i : I) :
    coordinatePullback I e Q (Pi.single i 1)=Q • (Pi.single (e.symm i) 1 : I→ℤ) := by
  funext j
  have he : e j=i ↔ j=e.symm i := by
    constructor
    · intro h
      exact e.injective (h.trans (e.apply_symm_apply i).symm)
    · rintro rfl
      exact e.apply_symm_apply i
  simp [coordinatePullback,Pi.single_apply,he,zsmul_eq_mul]

theorem character_single (i : I) :
    characterPullback I e Q (classOf I (Pi.single i 1))=
      Q • classOf I (Pi.single (e.symm i) 1) := by
  change classOf I (coordinatePullback I e Q (Pi.single i 1))=_
  rw [coordinate_single,map_zsmul]

theorem character_root (i j : I) :
    characterPullback I e Q (root I i j)=Q • root I (e.symm i) (e.symm j) := by
  simp only [root,map_sub,character_single,zsmul_sub]

theorem cocharacter_coroot (i j : I) :
    cocharacterPush I e Q (coroot I i j)=Q • coroot I (e i) (e j) := by
  apply Subtype.ext
  funext k
  have hi : e.symm k=i ↔ k=e i := by
    constructor
    · intro h
      exact e.symm.injective (h.trans (e.symm_apply_apply i).symm)
    · rintro rfl
      exact e.symm_apply_apply i
  have hj : e.symm k=j ↔ k=e j := by
    constructor
    · intro h
      exact e.symm.injective (h.trans (e.symm_apply_apply j).symm)
    · rintro rfl
      exact e.symm_apply_apply j
  simp [cocharacterPush,coroot,Pi.single_apply,hi,hj,zsmul_eq_mul]

variable (w : I→ℤ) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)

def rootPermutation : Equiv.Perm (BlockRoot I w) where
  toFun a := ⟨(e a.val.1,e a.val.2),e.injective.ne a.property.1,
    (he _ _).mpr a.property.2⟩
  invFun a := ⟨(e.symm a.val.1,e.symm a.val.2),e.symm.injective.ne a.property.1,
    (he _ _).mp (by simpa using a.property.2)⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv a := by apply Subtype.ext; simp

@[simp] theorem rootPermutation_val (a : BlockRoot I w) :
    (rootPermutation I e w he a).val=(e a.val.1,e a.val.2) := rfl

@[simp] theorem rootPermutation_symm_val (a : BlockRoot I w) :
    ((rootPermutation I e w he).symm a).val=(e.symm a.val.1,e.symm a.val.2) := rfl

theorem blockRoot_pullback (a : BlockRoot I w) :
    characterPullback I e Q (blockRoot I w a)=
      Q • blockRoot I w ((rootPermutation I e w he).symm a) :=
  character_root I e Q a.val.1 a.val.2

theorem blockCoroot_pushforward (a : BlockRoot I w) :
    cocharacterPush I e Q (blockCoroot I w a)=
      Q • blockCoroot I w (rootPermutation I e w he a) :=
  cocharacter_coroot I e Q a.val.1 a.val.2

end Feit.TypeARootFrobeniusR8

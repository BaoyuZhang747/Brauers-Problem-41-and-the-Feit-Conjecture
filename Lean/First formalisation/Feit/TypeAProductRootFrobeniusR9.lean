import Feit.TypeAProductTorusR8
import Feit.TypeARootFrobeniusR8

/-! Exact signed root and coroot permutations of the actual product lattices.
The SAME equality-weight root subset is preserved on both sides. The powers
are forward scalar factors; the root permutations are inverse. No geometric
duality, stable-torus coverage or character-series statement is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductRootFrobeniusR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeARootFrobeniusR8
open TypeAProductTorusR8
variable (I : Type*) [Fintype I] [DecidableEq I]

def reverseRoot (w : I→ℤ) : Equiv.Perm (BlockRoot I w) where
  toFun a := ⟨(a.val.2,a.val.1),a.property.1.symm,a.property.2.symm⟩
  invFun a := ⟨(a.val.2,a.val.1),a.property.1.symm,a.property.2.symm⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl

theorem blockRoot_reverse (w : I→ℤ) (a : BlockRoot I w) :
    blockRoot I w (reverseRoot I w a) = -blockRoot I w a := by
  change classOf I (Pi.single a.val.2 1-Pi.single a.val.1 1) =
    -classOf I (Pi.single a.val.1 1-Pi.single a.val.2 1)
  rw [←map_neg,neg_sub]

theorem blockCoroot_reverse (w : I→ℤ) (a : BlockRoot I w) :
    blockCoroot I w (reverseRoot I w a) = -blockCoroot I w a := by
  apply Subtype.ext
  change (Pi.single a.val.2 1 : I→ℤ)-Pi.single a.val.1 1 =
    -((Pi.single a.val.1 1 : I→ℤ)-Pi.single a.val.2 1)
  rw [neg_sub]

def localRootPermutation (e : Equiv.Perm I) (w : I→ℤ)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) (b : Bool) :
    Equiv.Perm (BlockRoot I w) :=
  (rootPermutation I e w he).trans (if b then reverseRoot I w else Equiv.refl _)

theorem local_root (e : Equiv.Perm I) (w : I→ℤ)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) (b : Bool) (q : ℤ)
    (a : BlockRoot I w) :
    characterPullback I e (if b then -q else q) (blockRoot I w a)=
      q • blockRoot I w ((localRootPermutation I e w he b).symm a) := by
  cases b
  · exact blockRoot_pullback I e q w he a
  · change characterPullback I e (-q) (blockRoot I w a)=_
    have h := blockRoot_pullback I e (-q) w he a
    rw [neg_smul] at h
    rw [h]
    change -(q • blockRoot I w ((rootPermutation I e w he).symm a)) =
      q • blockRoot I w ((rootPermutation I e w he).symm (reverseRoot I w a))
    have hr : (rootPermutation I e w he).symm (reverseRoot I w a)=
        reverseRoot I w ((rootPermutation I e w he).symm a) := by
      apply Subtype.ext
      rfl
    rw [hr,blockRoot_reverse]
    exact (zsmul_neg (blockRoot I w ((rootPermutation I e w he).symm a)) q).symm

theorem local_coroot (e : Equiv.Perm I) (w : I→ℤ)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) (b : Bool) (q : ℤ)
    (a : BlockRoot I w) :
    cocharacterPush I e (if b then -q else q) (blockCoroot I w a)=
      q • blockCoroot I w (localRootPermutation I e w he b a) := by
  cases b
  · exact blockCoroot_pushforward I e q w he a
  · change cocharacterPush I e (-q) (blockCoroot I w a)=
      q • blockCoroot I w (reverseRoot I w (rootPermutation I e w he a))
    rw [blockCoroot_pushforward I e (-q) w he,blockCoroot_reverse,neg_smul,smul_neg]

variable (J : Type*) [Fintype J] [DecidableEq J]
variable (s : Equiv.Perm J) (v : J→Equiv.Perm I) (w : I→ℤ)
variable (hv : ∀j i k,w (v j i)=w (v j k) ↔ w i=w k) (b : J→Bool)

def rootPermutation : Equiv.Perm (TypeAProductRootDatumR8.Roots J I w) where
  toFun a := (s a.1,localRootPermutation I (v a.1) w (hv a.1) (b a.1) a.2)
  invFun a := (s.symm a.1,(localRootPermutation I (v (s.symm a.1)) w
    (hv (s.symm a.1)) (b (s.symm a.1))).symm a.2)
  left_inv a := by simp
  right_inv a := by simp

theorem rootPermutation_inverse (a : TypeAProductRootDatumR8.Roots J I w) :
    (rootPermutation I J s v w hv b).symm (rootPermutation I J s v w hv b a)=a :=
  (rootPermutation I J s v w hv b).symm_apply_apply a

theorem primalPullback_root (q : J→ℤ) (a : TypeAProductRootDatumR8.Roots J I w) :
    primalPullback J I s v (fun j=>if b j then -q j else q j)
      (TypeAProductRootDatumR8.root J I w a)=
    q (s.symm a.1) • TypeAProductRootDatumR8.root J I w
      ((rootPermutation I J s v w hv b).symm a) := by
  funext j
  by_cases hj : j=s.symm a.1
  · subst j
    simpa only [primalPullback,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      TypeAProductRootDatumR8.root,rootPermutation,Equiv.coe_fn_symm_mk,
      Equiv.apply_symm_apply,Pi.single_eq_same,Pi.smul_apply] using
      local_root I (v (s.symm a.1)) w (hv (s.symm a.1)) (b (s.symm a.1))
        (q (s.symm a.1)) a.2
  · have hs : s j≠a.1 := by intro h; exact hj (s.injective (h.trans (s.apply_symm_apply a.1).symm))
    simp [primalPullback,TypeAProductRootDatumR8.root,rootPermutation,
      Pi.single_apply,hj,Ne.symm hj,hs,Ne.symm hs]

theorem oppositePullback_coroot (q : J→ℤ) (a : TypeAProductRootDatumR8.Roots J I w) :
    oppositePullback J I s v (fun j=>if b j then -q j else q j)
      (TypeAProductRootDatumR8.coroot J I w a)=
    q a.1 • TypeAProductRootDatumR8.coroot J I w
      (rootPermutation I J s v w hv b a) := by
  funext j
  by_cases hj : j=s a.1
  · subst j
    simpa only [oppositePullback,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      TypeAProductRootDatumR8.coroot,rootPermutation,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,Pi.single_eq_same,Pi.smul_apply] using
      local_coroot I (v a.1) w (hv a.1) (b a.1) (q a.1) a.2
  · have hs : s.symm j≠a.1 := by intro h; exact hj (s.symm.injective (h.trans (s.symm_apply_apply a.1).symm))
    simp [oppositePullback,TypeAProductRootDatumR8.coroot,rootPermutation,
      Pi.single_apply,hj,Ne.symm hj,hs,Ne.symm hs]

def lowerToFull (a : TypeAProductRootDatumR8.Roots J I w) :
    TypeAProductRootDatumR8.Roots J I (fun _=>0) :=
  (a.1,⟨a.2.val,a.2.property.1,rfl⟩)

theorem lower_to_full_commute (a : TypeAProductRootDatumR8.Roots J I w) :
    lowerToFull I J w (rootPermutation I J s v w hv b a)=
      rootPermutation I J s v (fun _=>0) (fun _ _ _=>Iff.rfl) b
        (lowerToFull I J w a) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    cases hb : b a.1 <;> simp [rootPermutation,lowerToFull,localRootPermutation,hb,
      TypeARootFrobeniusR8.rootPermutation,reverseRoot]

theorem lower_to_full_root (a : TypeAProductRootDatumR8.Roots J I w) :
    TypeAProductRootDatumR8.root J I (fun _=>0) (lowerToFull I J w a)=
      TypeAProductRootDatumR8.root J I w a := rfl

theorem lower_to_full_coroot (a : TypeAProductRootDatumR8.Roots J I w) :
    TypeAProductRootDatumR8.coroot J I (fun _=>0) (lowerToFull I J w a)=
      TypeAProductRootDatumR8.coroot J I w a := rfl

end Feit.TypeAProductRootFrobeniusR9

import Feit.TypeABlockRootDatumR8
import Mathlib.LinearAlgebra.Pi

/-! The genuine finite product of the same equal-weight SL root datum.
Each factor retains its own common-scalar quotient and sum-zero lattice.
The dual is the actual flip of this product pairing, not a single quotient
by a common scalar shared across all factors. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductRootDatumR8
open TypeADiagonalLatticesR8 TypeABlockRootDatumR8
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

abbrev Characters := J→Character I
abbrev Cocharacters := J→Cocharacter I
abbrev Roots (w : I→ℤ) := J×BlockRoot I w

def productPairing : Characters J I→ₗ[ℤ]Cocharacters J I→ₗ[ℤ]ℤ where
  toFun x :=
    { toFun := fun y=>∑j,linearPairing I (x j) (y j)
      map_add' := by intros; simp [map_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  map_add' := by intros; ext; simp [map_add,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum]

@[simp] theorem productPairing_apply (x : Characters J I) (y : Cocharacters J I) :
    productPairing J I x y=∑j,pairing I (x j) (y j) := rfl

@[simp] theorem pair_single_right (x : Characters J I) (j : J) (y : Cocharacter I) :
    productPairing J I x (Pi.single j y)=linearPairing I (x j) y := by
  simp [productPairing,Pi.single_apply,apply_ite]

@[simp] theorem pair_single_left (j : J) (x : Character I) (y : Cocharacters J I) :
    productPairing J I (Pi.single j x) y=linearPairing I x (y j) := by
  simp [productPairing,Pi.single_apply,apply_ite,ite_apply]

theorem left_bijective (i₀ : I) : Function.Bijective (productPairing J I) := by
  constructor
  · intro x z h
    funext j
    apply (linearPairing_left_bijective I i₀).injective
    apply LinearMap.ext
    intro y
    have he := congrArg (fun f : Cocharacters J I→ₗ[ℤ]ℤ=>f (Pi.single j y)) h
    simpa only [pair_single_right] using he
  · intro f
    let fj (j : J) : Cocharacter I→ₗ[ℤ]ℤ :=
      f.comp (LinearMap.single ℤ (fun _ : J=>Cocharacter I) j)
    choose x hx using fun j=>(linearPairing_left_bijective I i₀).surjective (fj j)
    refine ⟨x,?_⟩
    apply LinearMap.ext
    intro y
    change (∑j,linearPairing I (x j) (y j))=f y
    simp_rw [hx]
    change (∑j,f (Pi.single j (y j)))=f y
    rw [←map_sum,Finset.univ_sum_single]

theorem right_bijective : Function.Bijective (productPairing J I).flip := by
  constructor
  · intro y z h
    funext j
    apply (linearPairing_right_bijective I).injective
    apply LinearMap.ext
    intro x
    have he := congrArg (fun f : Characters J I→ₗ[ℤ]ℤ=>f (Pi.single j x)) h
    simpa only [LinearMap.flip_apply,pair_single_left] using he
  · intro f
    let fj (j : J) : Character I→ₗ[ℤ]ℤ :=
      f.comp (LinearMap.single ℤ (fun _ : J=>Character I) j)
    choose y hy using fun j=>(linearPairing_right_bijective I).surjective (fj j)
    refine ⟨y,?_⟩
    apply LinearMap.ext
    intro x
    change (∑j,(linearPairing I).flip (y j) (x j))=f x
    simp_rw [hy]
    change (∑j,f (Pi.single j (x j)))=f x
    rw [←map_sum,Finset.univ_sum_single]

theorem perfect (i₀ : I) : (productPairing J I).IsPerfPair :=
  ⟨left_bijective J I i₀,right_bijective J I⟩

instance characterFinite : Module.Finite ℤ (Characters J I) := inferInstance

theorem cocharacterFinite (i₀ : I) : Module.Finite ℤ (Cocharacters J I) := by
  letI := TypeABlockRootDatumR8.cocharacterFinite I i₀
  infer_instance

def root (w : I→ℤ) (a : Roots J I w) : Characters J I :=
  Pi.single a.1 (blockRoot I w a.2)

def coroot (w : I→ℤ) (a : Roots J I w) : Cocharacters J I :=
  Pi.single a.1 (blockCoroot I w a.2)

theorem root_nonzero (w : I→ℤ) (a : BlockRoot I w) : blockRoot I w a≠0 := by
  intro h
  have he := block_pairing I w a
  rw [h,map_zero] at he
  norm_num at he

theorem coroot_nonzero (w : I→ℤ) (a : BlockRoot I w) : blockCoroot I w a≠0 := by
  intro h
  have he := block_pairing I w a
  rw [h,map_zero] at he
  norm_num at he

theorem root_injective (i₀ : I) (w : I→ℤ) : Function.Injective (root J I w) := by
  intro a b h
  have hj : a.1=b.1 := by
    by_contra hn
    have he := congrFun h a.1
    exact root_nonzero I w a.2 (by simpa [root,Pi.single_apply,hn,Ne.symm hn] using he)
  apply Prod.ext hj
  apply root_pair_injective I i₀ w
  have he := congrFun h a.1
  simpa [root,hj] using he

theorem coroot_injective (w : I→ℤ) : Function.Injective (coroot J I w) := by
  intro a b h
  have hj : a.1=b.1 := by
    by_contra hn
    have he := congrFun h a.1
    exact coroot_nonzero I w a.2 (by simpa [coroot,Pi.single_apply,hn,Ne.symm hn] using he)
  apply Prod.ext hj
  apply coroot_pair_injective I w
  have he := congrFun h a.1
  simpa [coroot,hj] using he

def reflection (w : I→ℤ) (a : Roots J I w) : Equiv.Perm (Roots J I w) where
  toFun b := (b.1,if b.1=a.1 then TypeABlockRootDatumR8.reflection I w a.2 b.2 else b.2)
  invFun b := (b.1,if b.1=a.1 then (TypeABlockRootDatumR8.reflection I w a.2).symm b.2 else b.2)
  left_inv b := by
    rcases b with ⟨j,b⟩
    by_cases h : j=a.1 <;> simp [h]
  right_inv b := by
    rcases b with ⟨j,b⟩
    by_cases h : j=a.1 <;> simp [h]

theorem pair_roots (w : I→ℤ) (a b : Roots J I w) :
    productPairing J I (root J I w a) (coroot J I w b)=
      if a.1=b.1 then pairing I (blockRoot I w a.2) (blockCoroot I w b.2) else 0 := by
  change productPairing J I (Pi.single a.1 (blockRoot I w a.2))
    (Pi.single b.1 (blockCoroot I w b.2))=_
  rw [pair_single_right]
  by_cases h : a.1=b.1
  · simp [h]
  · simp [Pi.single_apply,h,Ne.symm h]

theorem reflection_root (i₀ : I) (w : I→ℤ) (a b : Roots J I w) :
    root J I w b-productPairing J I (root J I w b) (coroot J I w a) • root J I w a=
      root J I w (reflection J I w a b) := by
  have hh := (specialDatum I i₀ w).reflectionPerm_root a.2 b.2
  change blockRoot I w b.2-pairing I (blockRoot I w b.2) (blockCoroot I w a.2) •
    blockRoot I w a.2=blockRoot I w (TypeABlockRootDatumR8.reflection I w a.2 b.2) at hh
  rw [pair_roots]
  by_cases hj : b.1=a.1
  · rw [if_pos hj]
    funext k
    by_cases hk : k=a.1
    · subst k
      simpa [root,reflection,hj] using hh
    · simp [root,reflection,hj,Pi.single_apply,hk,Ne.symm hk]
  · simp [root,reflection,hj]

theorem reflection_coroot (i₀ : I) (w : I→ℤ) (a b : Roots J I w) :
    coroot J I w b-productPairing J I (root J I w a) (coroot J I w b) • coroot J I w a=
      coroot J I w (reflection J I w a b) := by
  have hh := (specialDatum I i₀ w).reflectionPerm_coroot a.2 b.2
  change blockCoroot I w b.2-pairing I (blockRoot I w a.2) (blockCoroot I w b.2) •
    blockCoroot I w a.2=blockCoroot I w (TypeABlockRootDatumR8.reflection I w a.2 b.2) at hh
  rw [pair_roots]
  by_cases hj : b.1=a.1
  · rw [if_pos hj.symm]
    funext k
    by_cases hk : k=a.1
    · subst k
      simpa [coroot,reflection,hj] using hh
    · simp [coroot,reflection,hj,Pi.single_apply,hk,Ne.symm hk]
  · simp [coroot,reflection,hj,Ne.symm hj]

def specialDatum (i₀ : I) (w : I→ℤ) :
    RootDatum (Roots J I w) (Characters J I) (Cocharacters J I) where
  toLinearMap := productPairing J I
  isPerfPair_toLinearMap := perfect J I i₀
  root := ⟨root J I w,root_injective J I i₀ w⟩
  coroot := ⟨coroot J I w,coroot_injective J I w⟩
  root_coroot_two a := by
    change productPairing J I (root J I w a) (coroot J I w a)=2
    rw [pair_roots,if_pos rfl]
    exact block_pairing I w a.2
  reflectionPerm := reflection J I w
  reflectionPerm_root := reflection_root J I i₀ w
  reflectionPerm_coroot := reflection_coroot J I i₀ w

def projectiveDatum (i₀ : I) (w : I→ℤ) :
    RootDatum (Roots J I w) (Cocharacters J I) (Characters J I) :=
  (specialDatum J I i₀ w).flip

@[simp] theorem projectiveDatum_flip (i₀ : I) (w : I→ℤ) :
    (projectiveDatum J I i₀ w).flip=specialDatum J I i₀ w := rfl

end Feit.TypeAProductRootDatumR8

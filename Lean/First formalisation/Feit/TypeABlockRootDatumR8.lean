import Feit.TypeADiagonalLatticesR8
import Feit.ImportedLinearAlgebraRootSystemDefsR8
import Mathlib.RingTheory.Finiteness.Basic

/-! The genuine integral root datum on the determinant-one diagonal
lattices, with exactly the equal-weight roots of a block Levi. The
projective dual datum is its literal flip. Perfectness, finite generation,
root embeddings and both reflection identities are proved from coordinates.
No reductivity, duality-recognition or series input is supplied. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeABlockRootDatumR8
open TypeADiagonalLatticesR8
variable (I : Type*) [Fintype I] [DecidableEq I]

def linearPairing : Character I →ₗ[ℤ] Cocharacter I →ₗ[ℤ] ℤ :=
  (addMonoidHomLequivInt ℤ).toLinearMap.comp (pairing I).toIntLinearMap

@[simp] theorem linearPairing_apply (x : Character I) (y : Cocharacter I) :
    linearPairing I x y=pairing I x y := rfl

@[simp] theorem pairing_coordinate (i : I) (y : Cocharacter I) :
    pairing I (classOf I (Pi.single i 1)) y=y.val i := by
  simp [pairing_class,Pi.single_apply]

theorem class_expansion (a : I→ℤ) :
    (∑i,a i • classOf I (Pi.single i 1))=classOf I a := by
  simpa only [map_sum,map_zsmul] using congrArg (classOf I) (pi_eq_sum_univ' a).symm

theorem sum_coordinate_classes : (∑i,classOf I (Pi.single i 1))=0 := by
  rw [←map_sum]
  have h : (∑i,(Pi.single i 1 : I→ℤ))=constant I 1 := by
    funext j
    simp [constant,Pi.single_apply]
  rw [h]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨1,rfl⟩

theorem linearPairing_left_bijective (i₀ : I) : Function.Bijective (linearPairing I) :=
  (addMonoidHomLequivInt ℤ).bijective.comp
    ⟨pairing_injective I i₀,pairing_surjective I i₀⟩

theorem linearPairing_right_bijective : Function.Bijective (linearPairing I).flip := by
  constructor
  · intro y z h
    apply Subtype.ext
    funext i
    have he := congrArg (fun f : Character I→ₗ[ℤ]ℤ=>f (classOf I (Pi.single i 1))) h
    simpa only [LinearMap.flip_apply,linearPairing_apply,pairing_coordinate] using he
  · intro f
    let y : Cocharacter I := ⟨fun i=>f (classOf I (Pi.single i 1)),by
      change (∑i,f (classOf I (Pi.single i 1)))=0
      rw [←map_sum,sum_coordinate_classes,map_zero]⟩
    refine ⟨y,?_⟩
    ext x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
    change (∑i,a i*f (classOf I (Pi.single i 1)))=f (classOf I a)
    have h := congrArg f (class_expansion I a)
    simpa using h

theorem perfect (i₀ : I) : (linearPairing I).IsPerfPair :=
  ⟨linearPairing_left_bijective I i₀,linearPairing_right_bijective I⟩

def cocharacterProjection (i₀ : I) : (I→ℤ)→+Cocharacter I where
  toFun a := ∑i,a i • coroot I i i₀
  map_zero' := by simp
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]

theorem cocharacterProjection_surjective (i₀ : I) :
    Function.Surjective (cocharacterProjection I i₀) := by
  intro y
  exact ⟨y.val,coroot_expansion I i₀ y⟩

instance characterFinite : Module.Finite ℤ (Character I) :=
  Module.Finite.of_surjective (classOf I).toIntLinearMap
    (QuotientAddGroup.mk'_surjective (constant I).range)

theorem cocharacterFinite (i₀ : I) : Module.Finite ℤ (Cocharacter I) :=
  Module.Finite.of_surjective (cocharacterProjection I i₀).toIntLinearMap
    (cocharacterProjection_surjective I i₀)

/-- A sum-zero vector cannot become zero by quotienting common constants. -/
theorem class_sumZero_injective (i₀ : I) :
    Function.Injective (fun y : Cocharacter I=>classOf I y.val) := by
  intro y z h
  have hm : y.val-z.val ∈ (constant I).range := QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨c,hc⟩ := hm
  have hsum := congrArg (total I) hc
  have hy : total I y.val=0 := y.property
  have hz : total I z.val=0 := z.property
  rw [map_sub,hy,hz,sub_self] at hsum
  have hc0 : (Fintype.card I : ℤ)*c=0 := by
    simpa [total,constant] using hsum
  have hcard : (Fintype.card I : ℤ)≠0 := by
    letI : Nonempty I := ⟨i₀⟩
    exact_mod_cast Fintype.card_ne_zero
  have hc' : c=0 := (mul_eq_zero.mp hc0).resolve_left hcard
  apply Subtype.ext
  apply sub_eq_zero.mp
  change y.val-z.val=fun _=>0
  simpa [hc',constant] using hc.symm

theorem coroot_pair_injective (w : I→ℤ) : Function.Injective (blockCoroot I w) := by
  intro a b h
  have hv : (Pi.single a.val.1 1 : I→ℤ)-Pi.single a.val.2 1=
      Pi.single b.val.1 1-Pi.single b.val.2 1 := congrArg Subtype.val h
  have hfirst : a.val.1=b.val.1 := by
    by_contra hn
    have he := congrFun hv a.val.1
    by_cases hb : b.val.2=a.val.1
    · simp [Pi.single_apply,a.property.1,Ne.symm a.property.1,hn,Ne.symm hn,hb] at he
    · simp [Pi.single_apply,a.property.1,Ne.symm a.property.1,hn,Ne.symm hn,hb] at he
  have hsecond : a.val.2=b.val.2 := by
    have he := congrFun hv a.val.2
    by_contra hn
    simp [Pi.single_apply,a.property.1,Ne.symm a.property.1,←hfirst,hn,Ne.symm hn] at he
  exact Subtype.ext (Prod.ext hfirst hsecond)

theorem root_pair_injective (i₀ : I) (w : I→ℤ) : Function.Injective (blockRoot I w) := by
  intro a b h
  apply coroot_pair_injective I w
  apply class_sumZero_injective I i₀
  exact h

/-- Reflection is the literal interchange of the two matrix coordinates. -/
theorem swap_coordinates (a : I→ℤ) (i j : I) (hij : i≠j) :
    a-(a i-a j) • ((Pi.single i 1 : I→ℤ)-Pi.single j 1)=
      fun k=>a (Equiv.swap i j k) := by
  funext k
  by_cases hki : k=i
  · subst k
    simp [Pi.single_apply,hij,Ne.symm hij]
  · by_cases hkj : k=j
    · subst k
      simp [Pi.single_apply,hij,Ne.symm hij]
    · simp [Pi.single_apply,Equiv.swap_apply_of_ne_of_ne hki hkj,hki,hkj,
        Ne.symm hki,Ne.symm hkj]

private theorem swap_single (i j k : I) :
    (fun t=>(Pi.single k 1 : I→ℤ) (Equiv.swap i j t))=
      Pi.single (Equiv.swap i j k) 1 := by
  funext t
  simp only [Pi.single_apply,Equiv.swap_apply_eq_iff]

theorem coroot_swap (i j k l : I) (hij : i≠j) :
    coroot I k l-((coroot I k l).val i-(coroot I k l).val j) • coroot I i j=
      coroot I (Equiv.swap i j k) (Equiv.swap i j l) := by
  apply Subtype.ext
  change ((Pi.single k 1 : I→ℤ)-Pi.single l 1)-
    (((Pi.single k 1-Pi.single l 1 : I→ℤ)) i-
      ((Pi.single k 1-Pi.single l 1 : I→ℤ)) j) •
      ((Pi.single i 1 : I→ℤ)-Pi.single j 1)=_
  rw [swap_coordinates I _ i j hij]
  change (fun t=>(Pi.single k 1 : I→ℤ) (Equiv.swap i j t))-
    (fun t=>(Pi.single l 1 : I→ℤ) (Equiv.swap i j t))=_
  rw [swap_single,swap_single]
  rfl

@[simp] theorem pairing_root (i j : I) (y : Cocharacter I) :
    pairing I (root I i j) y=y.val i-y.val j := by
  simp [root,pairing_class,sub_mul,Finset.sum_sub_distrib,Pi.single_apply]

theorem root_swap (i j k l : I) (hij : i≠j) :
    root I k l-pairing I (root I k l) (coroot I i j) • root I i j=
      root I (Equiv.swap i j k) (Equiv.swap i j l) := by
  have h := congrArg (fun y : Cocharacter I=>classOf I y.val) (coroot_swap I i j k l hij)
  change classOf I ((coroot I k l).val-
    ((coroot I k l).val i-(coroot I k l).val j) • (coroot I i j).val)=_ at h
  rw [map_sub,map_zsmul] at h
  change classOf I (Pi.single k 1-Pi.single l 1)-
    pairing I (classOf I (Pi.single k 1-Pi.single l 1)) (coroot I i j) •
      classOf I (Pi.single i 1-Pi.single j 1)=_
  rw [pairing_coroot]
  simpa only [coroot, root] using h

theorem swap_weight (w : I→ℤ) (a : BlockRoot I w) (k : I) :
    w (Equiv.swap a.val.1 a.val.2 k)=w k := by
  by_cases h1 : k=a.val.1
  · subst k
    simpa using a.property.2.symm
  · by_cases h2 : k=a.val.2
    · subst k
      simpa using a.property.2
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def reflection (w : I→ℤ) (a : BlockRoot I w) : Equiv.Perm (BlockRoot I w) where
  toFun b := ⟨(Equiv.swap a.val.1 a.val.2 b.val.1,
    Equiv.swap a.val.1 a.val.2 b.val.2),
    (Equiv.swap _ _).injective.ne b.property.1,by
      rw [swap_weight I w a,swap_weight I w a];exact b.property.2⟩
  invFun b := ⟨(Equiv.swap a.val.1 a.val.2 b.val.1,
    Equiv.swap a.val.1 a.val.2 b.val.2),
    (Equiv.swap _ _).injective.ne b.property.1,by
      rw [swap_weight I w a,swap_weight I w a];exact b.property.2⟩
  left_inv b := by apply Subtype.ext; simp
  right_inv b := by apply Subtype.ext; simp

/-- The actual equal-weight block root datum of the determinant-one group. -/
def specialDatum (i₀ : I) (w : I→ℤ) :
    RootDatum (BlockRoot I w) (Character I) (Cocharacter I) where
  toLinearMap := linearPairing I
  isPerfPair_toLinearMap := perfect I i₀
  root := ⟨blockRoot I w,root_pair_injective I i₀ w⟩
  coroot := ⟨blockCoroot I w,coroot_pair_injective I w⟩
  root_coroot_two a := block_pairing I w a
  reflectionPerm := reflection I w
  reflectionPerm_root a b := root_swap I _ _ _ _ a.property.1
  reflectionPerm_coroot a b := by
    change coroot I b.val.1 b.val.2-
      pairing I (root I a.val.1 a.val.2) (coroot I b.val.1 b.val.2) •
      coroot I a.val.1 a.val.2=_
    rw [pairing_root]
    exact coroot_swap I _ _ _ _ a.property.1

/-- The PGL block datum exchanges the genuine character and cocharacter
lattices, including the same indexed roots and coroots. -/
def projectiveDatum (i₀ : I) (w : I→ℤ) :
    RootDatum (BlockRoot I w) (ProjectiveCharacter I) (ProjectiveCocharacter I) :=
  (specialDatum I i₀ w).flip

@[simp] theorem projectiveDatum_flip (i₀ : I) (w : I→ℤ) :
    (projectiveDatum I i₀ w).flip=specialDatum I i₀ w := rfl

end Feit.TypeABlockRootDatumR8

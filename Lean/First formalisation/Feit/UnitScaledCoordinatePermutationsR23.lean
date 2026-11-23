import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Matrix units that permute selected coordinate vectors up to unit scalars
form a subgroup. Distinct selected coordinates determine their permutation
uniquely over a nontrivial coefficient ring, giving an actual group action. -/
noncomputable section
open scoped Classical
namespace Feit.UnitScaledCoordinatePermutationsR23

variable {k I J : Type*} [CommRing k] [Fintype J] [DecidableEq J]
variable (ι : I → J)

def HasPermutation (u : (Matrix J J k)ˣ) (f : Equiv.Perm I) : Prop :=
  ∃ c : I → kˣ, ∀ i, u.val.mulVecLin (Pi.single (ι i) 1) =
    (c i).val • Pi.single (ι (f i)) 1

theorem hasPermutation_one : HasPermutation (k := k) ι 1 1 := by
  refine ⟨fun _ => 1, ?_⟩
  intro i
  simp [HasPermutation]

theorem hasPermutation_mul {u v : (Matrix J J k)ˣ} {f g : Equiv.Perm I}
    (hu : HasPermutation ι u f) (hv : HasPermutation ι v g) :
    HasPermutation ι (u * v) (f * g) := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := hv
  refine ⟨fun i => d i * c (g i), ?_⟩
  intro i
  change (u.val * v.val).mulVecLin (Pi.single (ι i) 1) =
    (d i * c (g i)).val • Pi.single (ι (f (g i))) 1
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hd, map_smul, hc,
    ← mul_smul, Units.val_mul]

theorem hasPermutation_inv {u : (Matrix J J k)ˣ} {f : Equiv.Perm I}
    (hu : HasPermutation ι u f) : HasPermutation ι u⁻¹ f⁻¹ := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨fun i => (c (f.symm i))⁻¹, ?_⟩
  intro i
  have hinj : Function.Injective u.val.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit u.isUnit
  apply hinj
  have hcancel (v : J → k) : u.val.mulVecLin ((u⁻¹).val.mulVecLin v) = v := by
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Units.mul_inv,
      Matrix.mulVecLin_one, LinearMap.id_apply]
  change u.val.mulVecLin ((u⁻¹).val.mulVecLin (Pi.single (ι i) 1)) =
    u.val.mulVecLin (((c (f.symm i))⁻¹).val • Pi.single (ι (f.symm i)) 1)
  rw [hcancel, map_smul, hc, Equiv.apply_symm_apply, ← mul_smul,
    Units.inv_mul, one_smul]

def preserving : Subgroup (Matrix J J k)ˣ where
  carrier := {u | ∃ f : Equiv.Perm I, HasPermutation ι u f}
  one_mem' := ⟨1, hasPermutation_one ι⟩
  mul_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f * g, hasPermutation_mul ι hf hg⟩
  inv_mem' := by
    rintro u ⟨f, hf⟩
    exact ⟨f⁻¹, hasPermutation_inv ι hf⟩

variable [Nontrivial k]

theorem hasPermutation_unique (hι : Function.Injective ι)
    {u : (Matrix J J k)ˣ} {f g : Equiv.Perm I}
    (hf : HasPermutation ι u f) (hg : HasPermutation ι u g) : f = g := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  apply Equiv.ext
  intro i
  by_contra hne
  have hne' : ι (f i) ≠ ι (g i) := fun h => hne (hι h)
  have h := congrFun ((hc i).symm.trans (hd i)) (ι (f i))
  have hz : (c i).val = 0 := by
    simpa [Pi.single_apply, hne', Ne.symm hne'] using h
  exact (Units.ne_zero (c i)) hz

def action (hι : Function.Injective ι) : preserving (k := k) ι →* Equiv.Perm I where
  toFun u := Classical.choose u.property
  map_one' := hasPermutation_unique ι hι
    (Classical.choose_spec (1 : preserving (k := k) ι).property) (hasPermutation_one ι)
  map_mul' u v := hasPermutation_unique ι hι
    (Classical.choose_spec (u * v).property)
    (hasPermutation_mul ι (Classical.choose_spec u.property) (Classical.choose_spec v.property))

theorem action_hasPermutation (hι : Function.Injective ι) (u : preserving (k := k) ι) :
    HasPermutation ι u.val (action ι hι u) :=
  Classical.choose_spec u.property

theorem action_eq (hι : Function.Injective ι) (u : preserving (k := k) ι)
    (f : Equiv.Perm I) (hf : HasPermutation ι u.val f) : action ι hι u = f :=
  hasPermutation_unique ι hι (action_hasPermutation ι hι u) hf

end Feit.UnitScaledCoordinatePermutationsR23

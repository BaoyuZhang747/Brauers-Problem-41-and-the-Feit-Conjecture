import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Permutation wreath groups with the right-action convention

The concrete group core and coefficient subgroup are adapted from
Baoyu Zhang, `ModularRep.PaperProofs.OddTwoWreathReflection`, lines 205–296,
in https://github.com/BaoyuZhang747/ModularRep-Lean at commit
`1623a626227f65670d035dbfa1170f07554ea2a8`.
Source SHA256: `7fdda28656fbc456900420ef71f52609fd65c2b161bcd6ae963f196eef91bf39`.
Licensed under Apache-2.0; see `licenses/ModularRep-APACHE-2.0.txt`.

Changes: moved to `Feit`, removed unrelated centralizer/reflection geometry,
and added concrete base/permutation embeddings, projection, normality and
factorization. No character source or extension existence assumption is used.

The multiplication is `(f,a)(g,b) = (fun w => f (rho b w) * g w, a*b)`.
This convention is retained literally for the subsequent tensor action.
-/

namespace Feit

universe u v w

variable {A : Type v} {Ω : Type w} [Group A]

/-- A permutation wreath group in the right-action convention. -/
@[ext]
structure PermutationWreathProduct (H : Type u) (rho : A →* Equiv.Perm Ω) where
  left : Ω → H
  right : A

namespace PermutationWreathProduct

variable {H : Type u} [Group H] {rho : A →* Equiv.Perm Ω}

instance : Mul (PermutationWreathProduct H rho) where
  mul x y := ⟨fun ω => x.left (rho y.right ω) * y.left ω, x.right * y.right⟩

@[simp] theorem mul_left (x y : PermutationWreathProduct H rho) (ω : Ω) :
    (x * y).left ω = x.left (rho y.right ω) * y.left ω := rfl

@[simp] theorem mul_right (x y : PermutationWreathProduct H rho) :
    (x * y).right = x.right * y.right := rfl

instance : One (PermutationWreathProduct H rho) where
  one := ⟨1, 1⟩

@[simp] theorem one_left (ω : Ω) : (1 : PermutationWreathProduct H rho).left ω = 1 := rfl
@[simp] theorem one_right : (1 : PermutationWreathProduct H rho).right = 1 := rfl

instance : Inv (PermutationWreathProduct H rho) where
  inv x := ⟨fun ω => (x.left (rho x.right⁻¹ ω))⁻¹, x.right⁻¹⟩

@[simp] theorem inv_left (x : PermutationWreathProduct H rho) (ω : Ω) :
    x⁻¹.left ω = (x.left (rho x.right⁻¹ ω))⁻¹ := rfl
@[simp] theorem inv_right (x : PermutationWreathProduct H rho) :
    x⁻¹.right = x.right⁻¹ := rfl

instance : Group (PermutationWreathProduct H rho) where
  mul_assoc x y z := by ext ω <;> simp [mul_assoc]
  one_mul x := by ext ω <;> simp
  mul_one x := by ext ω <;> simp
  inv_mul_cancel x := by ext ω <;> simp

/-- Forget the group operations to identify the actual carrier. -/
def equivProd : PermutationWreathProduct H rho ≃ (Ω → H) × A where
  toFun x := (x.left, x.right)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite Ω] [Finite H] [Finite A] : Finite (PermutationWreathProduct H rho) :=
  by
    classical
    let := Fintype.ofFinite Ω
    let := Fintype.ofFinite H
    let := Fintype.ofFinite A
    exact Finite.of_injective equivProd equivProd.injective

noncomputable instance [Fintype Ω] [Fintype H] [Fintype A] : Fintype (PermutationWreathProduct H rho) :=
  by
    classical
    exact Fintype.ofEquiv ((Ω → H) × A) equivProd.symm

/-- The actual permutation-coordinate projection. -/
def projection : PermutationWreathProduct H rho →* A where
  toFun := fun x => x.right
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem projection_apply (x : PermutationWreathProduct H rho) :
    projection x = x.right := rfl

/-- The normal base group embeds with trivial permutation coordinate. -/
def baseEmbedding : (Ω → H) →* PermutationWreathProduct H rho where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext ω <;> simp

@[simp] theorem baseEmbedding_left (f : Ω → H) :
    (baseEmbedding (rho := rho) f).left = f := rfl
@[simp] theorem baseEmbedding_right (f : Ω → H) :
    (baseEmbedding (rho := rho) f).right = 1 := rfl

theorem baseEmbedding_injective : Function.Injective (baseEmbedding (H := H) (rho := rho)) := by
  intro f g h
  exact congrArg PermutationWreathProduct.left h

/-- The permutation group embeds with constant identity base coordinate. -/
def permutationEmbedding : A →* PermutationWreathProduct H rho where
  toFun a := ⟨1, a⟩
  map_one' := rfl
  map_mul' a b := by ext ω <;> simp

@[simp] theorem permutationEmbedding_left (a : A) (ω : Ω) :
    (permutationEmbedding (H := H) (rho := rho) a).left ω = 1 := rfl
@[simp] theorem permutationEmbedding_right (a : A) :
    (permutationEmbedding (H := H) (rho := rho) a).right = a := rfl

theorem permutationEmbedding_injective :
    Function.Injective (permutationEmbedding (H := H) (rho := rho)) := by
  intro a b h
  exact congrArg PermutationWreathProduct.right h

@[simp] theorem projection_baseEmbedding (f : Ω → H) :
    projection (baseEmbedding (rho := rho) f) = 1 := rfl
@[simp] theorem projection_permutationEmbedding (a : A) :
    projection (permutationEmbedding (H := H) (rho := rho) a) = a := rfl

theorem projection_surjective : Function.Surjective (projection (H := H) (rho := rho)) :=
  fun a => ⟨permutationEmbedding a, rfl⟩

/-- The base is precisely the kernel, with equality of actual subgroups. -/
theorem range_baseEmbedding_eq_ker_projection :
    (baseEmbedding (H := H) (rho := rho)).range = projection.ker := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    rfl
  · intro hx
    refine ⟨x.left, ?_⟩
    have hr : x.right = 1 := hx
    ext ω <;> simp [hr]

theorem baseEmbedding_range_normal :
    (baseEmbedding (H := H) (rho := rho)).range.Normal := by
  rw [range_baseEmbedding_eq_ker_projection]
  infer_instance

/-- Every group element is the permutation factor followed by the base factor. -/
theorem permutation_mul_base (x : PermutationWreathProduct H rho) :
    permutationEmbedding x.right * baseEmbedding x.left = x := by
  ext ω <;> simp

/-- Conjugation by the permutation factor has the inverse-index action. -/
theorem permutation_conj_base (a : A) (f : Ω → H) :
    permutationEmbedding (H := H) (rho := rho) a * baseEmbedding f *
      (permutationEmbedding a)⁻¹ = baseEmbedding (fun ω => f (rho a⁻¹ ω)) := by
  ext ω <;> simp

/-- The actual subgroup with all base entries in a prescribed subgroup. -/
def coefficientSubgroup (B : Subgroup H) : Subgroup (PermutationWreathProduct H rho) where
  carrier := {x | ∀ ω, x.left ω ∈ B}
  one_mem' _ := B.one_mem
  mul_mem' hx hy ω := B.mul_mem (hx (rho _ ω)) (hy ω)
  inv_mem' hx ω := B.inv_mem (hx (rho _ ω))

@[simp] theorem mem_coefficientSubgroup_iff (B : Subgroup H)
    (x : PermutationWreathProduct H rho) :
    x ∈ coefficientSubgroup B ↔ ∀ ω, x.left ω ∈ B := Iff.rfl

end PermutationWreathProduct
end Feit

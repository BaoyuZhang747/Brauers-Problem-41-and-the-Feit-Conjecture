import Feit.TensorCentralKernel
import Feit.WreathProduct
import Feit.OuterActions

/-!
# Product scalar kernels in the actual permutation wreath group

Coordinate maps preserving a common scalar character and permutations preserve
its finite product. This proves normality of the embedded product kernel in
the concrete right-action wreath group. In the source specialization, the
coordinate maps are actual ambient conjugation on the center of a normal
subgroup, and their scalar invariance follows from character invariance.
-/

noncomputable section

namespace Feit

universe u v w x

section Products

variable {I : Type u} [Fintype I] {D : Type v} {H : Type w} [Group D] [Group H]

/-- Apply the same actual group homomorphism at every coordinate. -/
def coordinateHom (j : D →* H) : (I → D) →* (I → H) where
  toFun d i := j (d i)
  map_one' := by funext i; exact map_one j
  map_mul' d e := by funext i; exact map_mul j (d i) (e i)

/-- The finite product of a common unit-valued scalar character. -/
def coordinateScalarHom (ω : D →* ℂˣ) : (I → D) →* ℂˣ where
  toFun d := ∏ i, ω (d i)
  map_one' := by simp
  map_mul' d e := by simp [Finset.prod_mul_distrib]

theorem coordinateScalarHom_invariant
    (ω : D →* ℂˣ) (a : I → D →* D)
    (ha : ∀ i d, ω (a i d) = ω d) (e : Equiv.Perm I) (d : I → D) :
    coordinateScalarHom ω (fun i => a i (d (e i))) = coordinateScalarHom ω d := by
  change (∏ i, ω (a i (d (e i)))) = ∏ i, ω (d i)
  simp_rw [ha]
  exact Equiv.prod_comp e (fun i => ω (d i))

theorem coordinateScalarHom_kernel_invariant
    (ω : D →* ℂˣ) (a : I → MulAut D)
    (ha : ∀ i d, ω (a i d) = ω d) (e : Equiv.Perm I) (d : I → D) :
    (fun i => a i (d (e i))) ∈ (coordinateScalarHom ω).ker ↔
      d ∈ (coordinateScalarHom ω).ker := by
  change coordinateScalarHom ω (fun i => (a i).toMonoidHom (d (e i))) = 1 ↔ _
  rw [coordinateScalarHom_invariant ω (fun i => (a i).toMonoidHom) ha e d]
  rfl

end Products

section CentralProducts

variable {I : Type u} [Fintype I] {T : Type v} [Group T]

/-- A tuple of central elements, viewed in the actual center of the product. -/
def centerTupleHom : (I → Subgroup.center T) →* Subgroup.center (I → T) where
  toFun d := ⟨fun i => (d i : T), by
    apply Subgroup.mem_center_iff.mpr
    intro g
    funext i
    exact Subgroup.mem_center_iff.mp (d i).property (g i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem centerTupleHom_surjective :
    Function.Surjective (centerTupleHom (I := I) (T := T)) := by
  intro z
  exact ⟨fun i => centerPiCoordinate (fun _ : I => T) i z, Subtype.ext rfl⟩

/-- The coordinate presentation of the scalar kernel is exactly the kernel
already calculated on the actual center of the product group. -/
theorem coordinate_central_scalar_kernel_eq
    (χ : OrdinaryIrreducibleCharacter T) :
    (coordinateScalarHom (I := I) χ.centralCharacter).ker.map
        (coordinateHom (Subgroup.center T).subtype) =
      (productCentralCharacter (fun _ : I => T) (fun _ => χ)).ker.map
        (Subgroup.center (I → T)).subtype := by
  ext g
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨centerTupleHom d, hd, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨d, rfl⟩ := centerTupleHom_surjective z
    exact ⟨d, hz, rfl⟩

/-- The central scalar kernel genuinely acts trivially in the constructed
irreducible tensor power; no scalar-action hypothesis is needed here. -/
theorem coordinate_central_scalar_kernel_le_finTensor_kernel
    [Finite T] (χ : OrdinaryIrreducibleCharacter T) (n : ℕ) :
    (coordinateScalarHom (I := Fin n) χ.centralCharacter).ker.map
        (coordinateHom (Subgroup.center T).subtype) ≤
      (finExternalTensor n (fun _ => T) (fun _ => χ)).representation.ker := by
  rw [coordinate_central_scalar_kernel_eq, productCentralCharacter_ker_map]
  exact inf_le_left

end CentralProducts

section Wreath

open PermutationWreathProduct

variable {I : Type u} [Fintype I] {D : Type v} {H : Type w} {A : Type x}
    [Group D] [Group H] [Group A] (p : A →* Equiv.Perm I)

/-- Embed the coefficient tuples using an actual homomorphism into the base. -/
def wreathCoordinateHom (j : D →* H) : (I → D) →* PermutationWreathProduct H p :=
  baseEmbedding.comp (coordinateHom j)

/-- The product scalar kernel, embedded in the actual wreath group. -/
def wreathScalarKernel (j : D →* H) (ω : D →* ℂˣ) :
    Subgroup (PermutationWreathProduct H p) :=
  (coordinateScalarHom ω).ker.map (wreathCoordinateHom p j)

/-- Normality follows from the actual coordinate conjugation formula and
scalar preservation. No kernel-invariance or normality conclusion is assumed. -/
theorem wreathScalarKernel_normal (j : D →* H) (ω : D →* ℂˣ)
    (a : H → D →* D)
    (hconj : ∀ h d, j (a h d) = h * j d * h⁻¹)
    (hω : ∀ h d, ω (a h d) = ω d) : (wreathScalarKernel p j ω).Normal := by
  refine ⟨?_⟩
  rintro z ⟨d, hd, rfl⟩ g
  let d' : I → D := fun i =>
    a (g.left (p g.right⁻¹ i)) (d (p g.right⁻¹ i))
  refine ⟨d', ?_, ?_⟩
  · change coordinateScalarHom ω d' = 1
    rw [coordinateScalarHom_invariant ω
      (fun i => a (g.left (p g.right⁻¹ i))) (fun i => hω _) (p g.right⁻¹) d]
    exact hd
  · ext i
    · change j (d' i) =
        (g * wreathCoordinateHom p j d * g⁻¹).left i
      simp only [d', hconj, mul_left, inv_left, inv_right,
        wreathCoordinateHom, MonoidHom.comp_apply, baseEmbedding_left,
        baseEmbedding_right, map_one, Equiv.Perm.one_apply, coordinateHom]
      rfl
    · simp [wreathCoordinateHom]

/-- A representation whose coefficient action has the computed product
scalar kills the embedded scalar kernel. This applies to both tensor actions
once their scalar formulas have been established. -/
theorem wreathScalarKernel_le_representation_kernel
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : D →* H) (ω : D →* ℂˣ)
    (R : Representation ℂ (PermutationWreathProduct H p) V)
    (hscalar : ∀ d : I → D,
      R (wreathCoordinateHom p j d) =
        (coordinateScalarHom ω d : ℂ) • (1 : Module.End ℂ V)) :
    wreathScalarKernel p j ω ≤ R.ker := by
  rintro z ⟨d, hd, rfl⟩
  change R (wreathCoordinateHom p j d) = 1
  rw [hscalar, show coordinateScalarHom ω d = 1 from hd]
  simp

end Wreath

namespace OrdinaryIrreducibleCharacter

variable {T : Type*} [Group T]

/-- An automorphism preserving the actual trace function also preserves its
unit-valued central character. -/
theorem centralCharacter_invariant_of_character_invariant
    (χ : OrdinaryIrreducibleCharacter T) (a : MulAut T)
    (ha : ∀ t, χ.character (a t) = χ.character t)
    (z : Subgroup.center T) :
    χ.centralCharacter (centerMapOfSurjective a.toMonoidHom a.surjective z) =
      χ.centralCharacter z := by
  apply Units.ext
  rw [χ.centralCharacter_coe_eq_character_div_degree,
    χ.centralCharacter_coe_eq_character_div_degree]
  exact congrArg (fun c : ℂ => c / (χ.degree : ℂ)) (ha z)

end OrdinaryIrreducibleCharacter

/-- The source specialization: the product of central-character kernels is
normal in the ambient wreath group because actual ambient conjugation fixes
the original irreducible character. -/
theorem wreath_centralCharacter_kernel_normal
    {I : Type u} [Fintype I] {H : Type w} {A : Type x} [Group H] [Group A]
    (p : A →* Equiv.Perm I) (T : Subgroup H) [T.Normal]
    (χ : OrdinaryIrreducibleCharacter T)
    (hχ : ∀ h t, χ.character (conjugationAction T h t) = χ.character t) :
    (wreathScalarKernel p (T.subtype.comp (Subgroup.center T).subtype)
      χ.centralCharacter).Normal := by
  apply wreathScalarKernel_normal p _ _
    (fun h => centerMapOfSurjective (conjugationAction T h).toMonoidHom
      (conjugationAction T h).surjective)
  · intro h z
    rfl
  · intro h z
    exact χ.centralCharacter_invariant_of_character_invariant
      (conjugationAction T h) (hχ h) z

end Feit

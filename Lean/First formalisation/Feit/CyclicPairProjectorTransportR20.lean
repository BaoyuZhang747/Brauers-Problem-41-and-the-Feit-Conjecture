import Feit.CyclicPairSwapActionR20
import Feit.TensorPairProjectorDiagonalR19

/-! The constructed ambient pair action transports the SAME actual commutant
projectors. Normal-group commutation follows from their intertwining property;
the original generator formula propagates through the literal ambient group.
No constituent-inertia equality or independently chosen model is assumed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CyclicPairProjectorTransportR20

private def transportSubgroup {A B I : Type*} [Monoid A] [Group B]
    (E : B →* A) (f : B →* Equiv.Perm I) (P : I → A) : Subgroup B where
  carrier := {a | ∀ i, E a * P i * E a⁻¹ = P (f a i)}
  one_mem' := by
    intro i
    simp only [inv_one, map_one, one_mul, mul_one, Equiv.Perm.one_apply]
  mul_mem' := by
    intro a b ha hb i
    calc
      E (a * b) * P i * E (a * b)⁻¹ =
          E a * (E b * P i * E b⁻¹) * E a⁻¹ := by
        rw [map_mul, mul_inv_rev, map_mul]
        simp only [mul_assoc]
      _ = P (f a (f b i)) := by rw [hb, ha]
      _ = P (f (a * b) i) := by rw [map_mul]; rfl
  inv_mem' := by
    intro a ha i
    have he : f a (f a⁻¹ i) = i := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have hh := ha (f a⁻¹ i)
    rw [he] at hh
    calc
      E a⁻¹ * P i * E (a⁻¹)⁻¹ =
          E a⁻¹ * (E a * P (f a⁻¹ i) * E a⁻¹) * E a := by rw [inv_inv, hh]
      _ = (E a⁻¹ * E a) * P (f a⁻¹ i) * (E a⁻¹ * E a) := by
        simp only [mul_assoc]
      _ = P (f a⁻¹ i) := by
        simp only [← map_mul, inv_mul_cancel, map_one, one_mul, mul_one]

open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open SourceHeckeComponentRangeR14 SourceHeckeCornerR2 RationalHeckeCornerR2
open MatrixComponentRangeR14

variable {H ι : Type*} [Ring H] [Algebra ℚ H] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  {K G V : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] (φ : MulAut G) (htwo : 2 ∣ orderOf φ)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (E : Representation K (Ambient φ) V)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = ρ g) (R : Hˣ)
  (hact : ∀ x y : H,
    (E.asGroupHom (generatorElement φ)).val *
        (image ρ α (x ⊗ₜ[ℚ] y)).toLinearMap *
        (E.asGroupHom (generatorElement φ)).inv =
      (image ρ α (y ⊗ₜ[ℚ] (R.val * x * R.inv))).toLinearMap)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Φ" => matrixDecomposition pn (ET) ρ α

include hrest hact in
theorem projector_conjugate (a : Ambient φ) (i j : ι) :
    E a * (component pn ρ (Φ) (i, j) 1).toLinearMap * E a⁻¹ =
      (component pn ρ (Φ) (CyclicPairSwapActionR20.action ι φ htwo a (i, j)) 1).toLinearMap := by
  let P : ι × ι → Module.End K V := fun p => (component pn ρ (Φ) p 1).toLinearMap
  let f := CyclicPairSwapActionR20.action ι φ htwo
  let S := transportSubgroup E f P
  have hn : ∀ g : G, (SemidirectProduct.inl g : Ambient φ) ∈ S := by
    intro g p
    change E (SemidirectProduct.inl g) * P p * E (SemidirectProduct.inl g)⁻¹ =
      P (CyclicPairSwapActionR20.action ι φ htwo (SemidirectProduct.inl g) p)
    rw [CyclicPairSwapActionR20.action_inl]
    change E (SemidirectProduct.inl g) * P p * E (SemidirectProduct.inl g)⁻¹ = P p
    have hc : E (SemidirectProduct.inl g) * P p = P p * E (SemidirectProduct.inl g) := by
      rw [hrest]
      exact ((component pn ρ (Φ) p 1).isIntertwining' g).symm
    rw [hc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hg : generatorElement φ ∈ S := by
    rintro ⟨i, j⟩
    change E (generatorElement φ) * (component pn ρ (Φ) (i, j) 1).toLinearMap *
      E (generatorElement φ)⁻¹ =
        (component pn ρ (Φ)
          (CyclicPairSwapActionR20.action ι φ htwo (generatorElement φ) (i, j)) 1).toLinearMap
    rw [CyclicPairSwapActionR20.action_generator]
    exact TensorPairProjectorDiagonalR19.original_component_swapped n eA ρ α
      (E.asGroupHom (generatorElement φ)) R hact i j
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
  have hr : a.right = generatorAut φ ^ z := by
    apply Subtype.ext
    exact hz.symm
  have hm : (SemidirectProduct.inr a.right : Ambient φ) ∈ S := by
    rw [hr, map_zpow]
    exact S.zpow_mem hg z
  have ha : a ∈ S := by
    rw [← SemidirectProduct.inl_left_mul_inr_right a]
    exact S.mul_mem (hn a.left) hm
  exact ha (i, j)

end Feit.CyclicPairProjectorTransportR20

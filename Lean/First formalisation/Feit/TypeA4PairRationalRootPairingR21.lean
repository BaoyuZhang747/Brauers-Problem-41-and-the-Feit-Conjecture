import Feit.TypeA4PairRootDatumR21
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Scalar extension of the actual integral norm-two root datum. The rational
carrier and coroot functionals are constructed from the original lattice basis;
the root index and reflection permutation are unchanged. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace Feit.TypeA4PairRationalRootPairingR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21

abbrev V := ℚ ⊗[ℤ] glued

def basis : Basis (Fin 8) ℚ V := rootBasis.baseChange ℚ

def rootMap : glued →ₗ[ℤ] V := TensorProduct.mk ℤ ℚ glued 1

theorem rootMap_injective : Function.Injective rootMap := by
  intro x y h
  apply rootBasis.repr.injective
  ext i
  have hi := congrArg (fun z : V => basis.repr z i) h
  change (basis.repr ((1 : ℚ) ⊗ₜ[ℤ] x)) i =
    (basis.repr ((1 : ℚ) ⊗ₜ[ℤ] y)) i at hi
  simp only [basis, Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one] at hi
  exact_mod_cast hi

/-- Extend a functional using the constructed rational basis. -/
def extend (f : Dual ℤ glued) : Dual ℚ V :=
  basis.constr ℚ (fun i => (f (rootBasis i) : ℚ))

theorem extend_basis (f : Dual ℤ glued) (i : Fin 8) :
    extend f (basis i) = (f (rootBasis i) : ℚ) :=
  basis.constr_basis ℚ _ i

theorem extend_rootMap (f : Dual ℤ glued) (x : glued) :
    extend f (rootMap x) = (f x : ℚ) := by
  have hi : f x = ∑ i, rootBasis.repr x i * f (rootBasis i) := by
    calc
      f x = f (∑ i, rootBasis.repr x i • rootBasis i) := by rw [rootBasis.sum_repr]
      _ = ∑ i, rootBasis.repr x i * f (rootBasis i) := by
        simp only [map_sum, map_zsmul, Int.zsmul_eq_mul]
  rw [extend, Basis.constr_apply_fintype]
  change (∑ i, ((rootBasis.baseChange ℚ).repr ((1 : ℚ) ⊗ₜ[ℤ] x)) i •
    (f (rootBasis i) : ℚ)) = (f x : ℚ)
  simp only [Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one, smul_eq_mul]
  rw [hi, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Int.cast_mul (rootBasis.repr x i) (f (rootBasis i)) :
    ((rootBasis.repr x i * f (rootBasis i) : ℤ) : ℚ) =
      (rootBasis.repr x i : ℚ) * (f (rootBasis i) : ℚ)).symm

theorem extend_injective : Function.Injective extend := by
  intro f g h
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun q : Dual ℚ V => q (rootMap x)) h
  rw [extend_rootMap, extend_rootMap] at hx
  exact_mod_cast hx

theorem extend_sub (f g : Dual ℤ glued) : extend (f - g) = extend f - extend g := by
  apply basis.ext
  intro i
  simp only [extend_basis, LinearMap.sub_apply, Int.cast_sub]

theorem extend_zsmul (z : ℤ) (f : Dual ℤ glued) :
    extend (z • f) = (z : ℚ) • extend f := by
  apply basis.ext
  intro i
  simp only [extend_basis, LinearMap.smul_apply, Int.zsmul_eq_mul, smul_eq_mul, Int.cast_mul]

def rootQ (r : Root) : V := rootMap r.val

def corootQ (r : Root) : Dual ℚ V := extend (coroot r)

theorem rootQ_injective : Function.Injective rootQ := by
  intro r s h
  exact Subtype.ext (rootMap_injective h)

theorem corootQ_injective : Function.Injective corootQ := by
  intro r s h
  exact coroot_injective (extend_injective h)

theorem corootQ_rootMap (r : Root) (x : glued) :
    corootQ r (rootMap x) = (pairingHom r.val x : ℚ) :=
  extend_rootMap (coroot r) x

theorem rootQ_reflection (r s : Root) :
    rootQ s - corootQ r (rootQ s) • rootQ r = rootQ (reflectionPerm r s) := by
  rw [show corootQ r (rootQ s) = (pairingHom r.val s.val : ℚ) from
    corootQ_rootMap r s.val]
  have hmap (x y : glued) :
      rootMap y - (pairingHom x y : ℚ) • rootMap x = rootMap (reflection x y) := by
    change rootMap y - (pairingHom x y : ℚ) • rootMap x =
      rootMap (y - pairingHom x y • x)
    rw [map_sub, map_zsmul, Int.cast_smul_eq_zsmul]
  exact hmap r.val s.val

theorem corootQ_reflection (r s : Root) :
    corootQ s - corootQ s (rootQ r) • corootQ r = corootQ (reflectionPerm r s) := by
  rw [show corootQ s (rootQ r) = (pairingHom s.val r.val : ℚ) from
    corootQ_rootMap s r.val]
  have h := congrArg extend (coroot_reflection r s)
  rw [extend_sub, extend_zsmul] at h
  exact h.symm

def pairing : RootPairing Root ℚ V (Dual ℚ V) := by
  letI : Module.Finite ℚ V := Module.Finite.of_basis basis
  letI : Module.Free ℚ V := Module.Free.of_basis basis
  exact
    { toLinearMap := Dual.eval ℚ V
      root := ⟨rootQ, rootQ_injective⟩
      coroot := ⟨corootQ, corootQ_injective⟩
      root_coroot_two := by
        intro r
        change corootQ r (rootQ r) = 2
        rw [show corootQ r (rootQ r) = (pairingHom r.val r.val : ℚ) from
          corootQ_rootMap r r.val, pairingHom_self r.val r.property]
        norm_num
      reflectionPerm := reflectionPerm
      reflectionPerm_root := rootQ_reflection
      reflectionPerm_coroot := corootQ_reflection }

theorem pairing_root (r : Root) : pairing.root r = rootMap r.val := rfl

theorem pairing_coroot (r : Root) : pairing.coroot r = extend (coroot r) := rfl

theorem pairing_value (r s : Root) : pairing.pairing r s = (datum.pairing r s : ℚ) :=
  corootQ_rootMap s r.val

theorem rootQ_basisRoot (i : Fin 8) : rootQ (basisRoot i) = basis i := by
  change (1 : ℚ) ⊗ₜ[ℤ] rootBasis i = rootBasis.baseChange ℚ i
  exact (rootBasis.baseChange_apply ℚ i).symm

end Feit.TypeA4PairRationalRootPairingR21

import Feit.CyclotomicGalois
import Mathlib.LinearAlgebra.TensorProduct.Subalgebra
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Nat.Squarefree

/-! Primitive complex roots span prime cyclotomic fields. This is the
prime step of the squarefree cyclotomic normal-basis argument. -/

noncomputable section
open scoped Classical Pointwise
namespace Feit.ConductorWidth

def primitiveSpan (n : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {z : ℂ | IsPrimitiveRoot z n}

theorem primitiveSpan_le (n : ℕ) :
    primitiveSpan n ≤ (cyclotomicField n).toSubalgebra.toSubmodule := by
  apply Submodule.span_le.mpr
  intro z hz
  exact mem_cyclotomicField_of_pow_eq_one hz.pow_eq_one

theorem primitiveSpan_prime (p : ℕ) (hp : p.Prime) :
    primitiveSpan p = (cyclotomicField p).toSubalgebra.toSubmodule := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let K := cyclotomicField p
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  let pb := hζ.powerBasis ℚ
  have hd : pb.dim = p - 1 := by
    rw [← pb.finrank, cyclotomicField_finrank, Nat.totient_prime hp]
  let b := pb.basis.map (Units.mulLeftLinearEquiv ℚ K (Units.mk0 ζ (hζ.ne_zero hp.ne_zero)))
  have hb (i : Fin pb.dim) : (b i : ℂ) ∈ primitiveSpan p := by
    have hi : i.val + 1 < p := by have := i.isLt; omega
    have hc : (i.val + 1).Coprime p :=
      (Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) hi hp).symm
    apply Submodule.subset_span
    change IsPrimitiveRoot ((b i : K) : ℂ) p
    have he : b i = ζ ^ (i.val + 1) := by
      change ζ * pb.basis i = _
      rw [pb.basis_eq_pow]
      change ζ * (hζ.powerBasis ℚ).gen ^ i.val = _
      rw [IsPrimitiveRoot.powerBasis_gen, pow_succ']
    rw [he]
    exact (hζ.pow_of_coprime _ hc).map_of_injective (f := K.val) Subtype.val_injective
  apply le_antisymm (primitiveSpan_le p)
  intro x hx
  let xK : K := ⟨x, hx⟩
  have hs : (⊤ : Submodule ℚ K) ≤ (primitiveSpan p).comap K.val.toLinearMap := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact hb i
  exact hs (show xK ∈ (⊤ : Submodule ℚ K) from Submodule.mem_top)

end Feit.ConductorWidth

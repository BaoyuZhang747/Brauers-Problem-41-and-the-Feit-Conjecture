import Feit.CompatibleResidueRootLift
import Feit.PrimeToResidueTorsion
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Construct the compatible root lift from an actual primitive integral
root and residue characteristic prime to its order. The lift is not an
arbitrary correspondence: it is the inverse of the actual residue map. -/

noncomputable section
namespace Feit.CompatibleResidueRootLift

universe u
variable {O k : Type u} [CommRing O] [IsDomain O] [Field k] [Algebra O k]
  {n : ℕ}

theorem of_primitiveRoot (hn : (n : k) ≠ 0) (ζ : Oˣ) (hζ : IsPrimitiveRoot ζ n) :
    CompatibleResidueRootLift O k n := by
  let : NeZero n := ⟨by intro h; simp [h] at hn⟩
  let f := (algebraMap O k).toMonoidHom
  have hred : IsPrimitiveRoot (Units.map f ζ) n := by
    rw [IsPrimitiveRoot.iff_orderOf]
    exact (PrimeToResidueTorsion.unit_orderOf (algebraMap O k) hn hζ.pow_eq_one).trans
      hζ.eq_orderOf.symm
  refine ⟨⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    have hm : Units.map f (x.val * y.val⁻¹) = 1 := by
      have h : Units.map f x.val = Units.map f y.val := congrArg Subtype.val hxy
      rw [map_mul, map_inv, h, mul_inv_cancel]
    apply mul_inv_eq_one.mp
    apply (PrimeToResidueTorsion.unit_eq_one_iff (algebraMap O k) hn ?_).mp hm
    rw [mul_pow, inv_pow, (mem_rootsOfUnity n x.val).mp x.property,
      (mem_rootsOfUnity n y.val).mp y.property]
    simp
  · intro y
    obtain ⟨j, _, hj⟩ := hred.eq_pow_of_mem_rootsOfUnity y.property
    refine ⟨⟨ζ ^ j, ?_⟩, ?_⟩
    · rw [mem_rootsOfUnity, pow_right_comm, hζ.pow_eq_one, one_pow]
    · apply Subtype.ext
      change Units.map f (ζ ^ j) = y.val
      rw [map_pow]
      exact hj

end Feit.CompatibleResidueRootLift

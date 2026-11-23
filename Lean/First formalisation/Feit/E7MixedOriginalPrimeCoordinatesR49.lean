import Feit.E7MixedOriginalPrimeLeviR49

/-! Coordinates in the literal two-factor L0, for the same Lang and mixed
H/M construction. This only transports the already constructed product
coordinates and uses the existing bounded powers theorem for cyclic groups. -/
noncomputable section
open scoped IsMulCommutative
namespace Feit.E7MixedOriginalPrimeCoordinatesR49
open E7MixedOriginalPrimeLeviR49 E7DiagonalPrimeLeviR44

variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]
  (iota : E7MixedOriginalPrimeLeviR49.Levi F →* X) (hiota : Function.Injective iota)
  (basis : Module.Basis (Fin 2) F E) (d : Eˣ)

include hiota in
theorem lower_commutative : IsMulCommutative (E7MixedOriginalPrimeLeviR49.lower iota basis d) := by
  let e := E7MixedOriginalPrimeLeviR49.lowerEquiv iota hiota basis d
  apply IsMulCommutative.of_comm
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, mul_comm x y]

theorem lower_bounded_coordinates (p : ℕ) [CharP F p]
    (hd : 0 < orderOf d) (hp : 0 < p)
    (l : E7MixedOriginalPrimeLeviR49.lower iota basis d) :
    ∃ r : ℕ, r < orderOf d ∧ ∃ t : ℕ, t < p ∧
      l = E7MixedOriginalPrimeLeviR49.c iota hiota basis d ^ r *
        E7MixedOriginalPrimeLeviR49.u iota hiota basis d ^ t := by
  classical
  let e := E7MixedOriginalPrimeLeviR49.lowerEquiv iota hiota basis d
  obtain ⟨x, rfl⟩ := e.surjective l
  have hcorder : orderOf (generator (normCorrected basis d)) = orderOf d :=
    (generator_order _).trans (orderOf_injective (normCorrected basis)
      (normCorrected_injective basis) d)
  have huorder : orderOf (generator (rootUnipotent (F := F))) = p :=
    (generator_order _).trans (rootUnipotent_order p)
  have hcf : IsOfFinOrder (generator (normCorrected basis d)) :=
    orderOf_pos_iff.mp (hcorder.symm ▸ hd)
  have huf : IsOfFinOrder (generator (rootUnipotent (F := F))) :=
    orderOf_pos_iff.mp (huorder.symm ▸ hp)
  obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp
    (hcf.mem_zpowers_iff_mem_range_orderOf.mp (generator_spans _ x.1))
  obtain ⟨t, ht, hxt⟩ := Finset.mem_image.mp
    (huf.mem_zpowers_iff_mem_range_orderOf.mp (generator_spans _ x.2))
  have hr' : r < orderOf d := by simpa only [Finset.mem_range, hcorder] using hr
  have ht' : t < p := by simpa only [Finset.mem_range, huorder] using ht
  refine ⟨r, hr', t, ht', ?_⟩
  change e x = e (generator (normCorrected basis d), 1) ^ r *
    e (1, generator (rootUnipotent (F := F))) ^ t
  rw [← map_pow, ← map_pow, ← map_mul]
  apply congrArg e
  apply Prod.ext
  · change x.1 = generator (normCorrected basis d) ^ r * (1 : Subgroup.zpowers (normCorrected basis d)) ^ t
    simpa only [one_pow, mul_one] using hxr.symm
  · change x.2 = (1 : Subgroup.zpowers (rootUnipotent (F := F))) ^ r * generator (rootUnipotent (F := F)) ^ t
    simpa only [one_pow, one_mul] using hxt.symm

set_option pp.maxSteps 20000 in
#check lower_commutative
set_option pp.maxSteps 20000 in
#check lower_bounded_coordinates
end Feit.E7MixedOriginalPrimeCoordinatesR49

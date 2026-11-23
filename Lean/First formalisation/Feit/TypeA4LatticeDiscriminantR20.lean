import Feit.TypeADiagonalLatticesR8
import Mathlib.Data.ZMod.Basic

/-! The actual sum-zero A4 lattice inside its existing integral dual.
The quotient is computed by the sum of coordinate representatives modulo five.
No identification with an E8 lattice or a finite reductive group is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeDiscriminantR20
open TypeADiagonalLatticesR8

def rootInclusion : Cocharacter (Fin 5) →+ Character (Fin 5) :=
  (classOf (Fin 5)).comp (total (Fin 5)).ker.subtype

theorem rootInclusion_coroot (i j : Fin 5) :
    rootInclusion (coroot (Fin 5) i j) = root (Fin 5) i j := rfl

theorem classOf_constant (c : ℤ) :
    classOf (Fin 5) (constant (Fin 5) c) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨c, rfl⟩

theorem rootInclusion_injective : Function.Injective rootInclusion := by
  apply (injective_iff_map_eq_zero rootInclusion).mpr
  intro y hy
  change classOf (Fin 5) y.val = 0 at hy
  obtain ⟨c, hc⟩ := (QuotientAddGroup.eq_zero_iff _).mp hy
  have hs : (5 : ℤ) * c = 0 := by
    calc
      (5 : ℤ) * c = ∑ _ : Fin 5, c := by simp
      _ = ∑ i, y.val i := congrArg (fun a : Fin 5 → ℤ => ∑ i, a i) hc
      _ = 0 := y.property
  have hc0 : c = 0 := by omega
  apply Subtype.ext
  calc
    y.val = constant (Fin 5) c := hc.symm
    _ = 0 := by rw [hc0]; rfl

def coordinateDegree : (Fin 5 → ℤ) →+ ZMod 5 where
  toFun a := ((∑ i, a i : ℤ) : ZMod 5)
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

theorem coordinateDegree_constant (c : ℤ) :
    coordinateDegree (constant (Fin 5) c) = 0 := by
  change ((∑ _ : Fin 5, c : ℤ) : ZMod 5) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ _ : Fin 5, c) 5).mpr
  exact ⟨c, by simp⟩

def discriminant : Character (Fin 5) →+ ZMod 5 :=
  QuotientAddGroup.lift _ coordinateDegree (by
    rintro _ ⟨c, rfl⟩
    exact coordinateDegree_constant c)

theorem discriminant_classOf (a : Fin 5 → ℤ) :
    discriminant (classOf (Fin 5) a) = ((∑ i, a i : ℤ) : ZMod 5) := rfl

theorem discriminant_rootInclusion (y : Cocharacter (Fin 5)) :
    discriminant (rootInclusion y) = 0 := by
  change ((∑ i, y.val i : ℤ) : ZMod 5) = 0
  have hy : ∑ i, y.val i = 0 := y.property
  rw [hy, Int.cast_zero]

theorem discriminant_surjective : Function.Surjective discriminant := by
  intro z
  refine ⟨classOf (Fin 5) (Pi.single 0 (z.val : ℤ)), ?_⟩
  rw [discriminant_classOf]
  simp

theorem root_range_eq_kernel : rootInclusion.range = discriminant.ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact discriminant_rootInclusion y
  · intro hx
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
    change ((∑ i, a i : ℤ) : ZMod 5) = 0 at hx
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, a i) 5).mp hx
    have hb : ∑ i, (a - constant (Fin 5) c) i = 0 := by
      simp [Pi.sub_apply, constant, Finset.sum_sub_distrib, hc]
    refine ⟨⟨a - constant (Fin 5) c, hb⟩, ?_⟩
    change classOf (Fin 5) (a - constant (Fin 5) c) = classOf (Fin 5) a
    rw [map_sub, classOf_constant, sub_zero]

/-- The original A4 root-to-dual quotient, with no supplied quotient map. -/
def quotientEquiv :
    Character (Fin 5) ⧸ rootInclusion.range ≃+ ZMod 5 :=
  (QuotientAddGroup.quotientAddEquivOfEq root_range_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective discriminant discriminant_surjective)

theorem quotientEquiv_mk (x : Character (Fin 5)) :
    quotientEquiv (QuotientAddGroup.mk' rootInclusion.range x) = discriminant x := rfl

theorem quotient_card : Nat.card (Character (Fin 5) ⧸ rootInclusion.range) = 5 := by
  rw [Nat.card_congr quotientEquiv.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem discriminant_neg (x : Character (Fin 5)) :
    discriminant (-x) = -discriminant x := map_neg discriminant x

/-- Every literal coordinate permutation acts trivially on the discriminant. -/
theorem discriminant_permuted_class (e : Equiv.Perm (Fin 5)) (a : Fin 5 → ℤ) :
    discriminant (classOf (Fin 5) (fun i => a (e i))) =
      discriminant (classOf (Fin 5) a) := by
  rw [discriminant_classOf, discriminant_classOf, Equiv.sum_comp]

/-- A sign and coordinate permutation give precisely that sign modulo five. -/
theorem discriminant_signed_class (s : ℤ) (e : Equiv.Perm (Fin 5)) (a : Fin 5 → ℤ) :
    discriminant (classOf (Fin 5) (fun i => s * a (e i))) =
      (s : ZMod 5) * discriminant (classOf (Fin 5) a) := by
  rw [discriminant_classOf, discriminant_classOf, ← Finset.mul_sum, Equiv.sum_comp,
    Int.cast_mul]

end Feit.TypeA4LatticeDiscriminantR20

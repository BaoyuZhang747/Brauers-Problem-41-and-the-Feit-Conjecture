import Feit.TypeA4PairSignedStabilizerR20
import Feit.TypeA4PairQuotientQuarterTurnR20

/-! The actual signed stabilizer acts faithfully on the existing index-five
glued/root-pair quotient, and realizes every unit of its ZMod5 coordinate.
The representative formula identifies this with the original lattice action.
Weyl-group and finite-group attachment remain separate. -/
noncomputable section
namespace Feit.TypeA4PairFaithfulQuotientActionR20
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open TypeA4PairSignedStabilizerR20 TypeA4PairQuotientQuarterTurnR20

theorem exists_exponent (f : glueSymmetries) :
    ∃ m : Fin 4, f.val = quarterTurn.toEquiv ^ m.val :=
  (signed_preserves_iff f.val).mp ((mem_glueSymmetries_iff f.val).mp f.property)

def exponent (f : glueSymmetries) : Fin 4 := (exists_exponent f).choose

theorem exponent_spec (f : glueSymmetries) :
    f.val = quarterTurn.toEquiv ^ (exponent f).val :=
  (exists_exponent f).choose_spec

def latticeImage (f : glueSymmetries) (x : glued) : glued :=
  ⟨f.val x.val,
    (((mem_glueSymmetries_iff f.val).mp f.property).2 x.val).mp x.property⟩

def quotientPermutation (f : glueSymmetries) : Equiv.Perm GlueQuotient :=
  quotientQuarterTurn.toEquiv ^ (exponent f).val

theorem glued_power_val (n : ℕ) (x : glued) :
    ((gluedQuarterTurn.toEquiv ^ n) x).val = (quarterTurn.toEquiv ^ n) x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih (gluedQuarterTurn x)

theorem quotient_power_mk (n : ℕ) (x : glued) :
    (quotientQuarterTurn.toEquiv ^ n)
        (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype)
        ((gluedQuarterTurn.toEquiv ^ n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (quotientQuarterTurn.toEquiv ^ n)
        (quotientQuarterTurn (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x)) = _
    rw [quotientQuarterTurn_mk]
    exact ih (gluedQuarterTurn x)

theorem quotientPermutation_mk (f : glueSymmetries) (x : glued) :
    quotientPermutation f (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (latticeImage f x) := by
  rw [quotientPermutation, quotient_power_mk]
  congr 1
  apply Subtype.ext
  rw [glued_power_val]
  exact congrArg (fun e : Equiv.Perm WeightPair => e x.val) (exponent_spec f).symm

/-- The same lattice action, descended to its actual quotient. -/
def quotientAction : glueSymmetries →* Equiv.Perm GlueQuotient where
  toFun := quotientPermutation
  map_one' := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (rootPair.comap glued.subtype) y
    rw [quotientPermutation_mk]
    rfl
  map_mul' f g := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (rootPair.comap glued.subtype) y
    change quotientPermutation (f * g)
        (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      quotientPermutation f (quotientPermutation g
        (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x))
    rw [quotientPermutation_mk, quotientPermutation_mk, quotientPermutation_mk]
    rfl

theorem quotientAction_mk (f : glueSymmetries) (x : glued) :
    quotientAction f (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (latticeImage f x) :=
  quotientPermutation_mk f x

theorem quotientAction_injective : Function.Injective quotientAction := by
  intro f g h
  have hp : (exponent f).val = (exponent g).val :=
    pow_injOn_Iio_orderOf
      (x := quotientQuarterTurn.toEquiv)
      (by simpa only [Set.mem_Iio, quotientQuarterTurn_order] using (exponent f).isLt)
      (by simpa only [Set.mem_Iio, quotientQuarterTurn_order] using (exponent g).isLt) h
  apply Subtype.ext
  rw [exponent_spec f, exponent_spec g, hp]

def powerElement (m : Fin 4) : glueSymmetries :=
  ⟨quarterTurn.toEquiv ^ m.val,
    (mem_glueSymmetries_iff _).mpr ⟨power_signed m, power_preserves m.val⟩⟩

theorem exponent_powerElement (m : Fin 4) : exponent (powerElement m) = m := by
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := quarterTurn.toEquiv)
    (by simpa only [Set.mem_Iio, quarterTurn_order] using (exponent (powerElement m)).isLt)
    (by simpa only [Set.mem_Iio, quarterTurn_order] using m.isLt)
  exact (exponent_spec (powerElement m)).symm

theorem quotientAction_powerElement (m : Fin 4) :
    quotientAction (powerElement m) = quotientQuarterTurn.toEquiv ^ m.val := by
  change quotientQuarterTurn.toEquiv ^ (exponent (powerElement m)).val = _
  rw [exponent_powerElement]

theorem all_units_realized (u : (ZMod 5)ˣ) :
    ∃ f : glueSymmetries, ∀ x : GlueQuotient,
      coordinate (quotientAction f x) = (u : ZMod 5) * coordinate x := by
  have h : ∀ v : (ZMod 5)ˣ, ∃ m : Fin 4, (2 : ZMod 5) ^ m.val = (v : ZMod 5) := by
    decide
  obtain ⟨m, hm⟩ := h u
  refine ⟨powerElement m, ?_⟩
  intro x
  rw [quotientAction_powerElement, quotientQuarterTurn_power_coordinate, hm]

end Feit.TypeA4PairFaithfulQuotientActionR20

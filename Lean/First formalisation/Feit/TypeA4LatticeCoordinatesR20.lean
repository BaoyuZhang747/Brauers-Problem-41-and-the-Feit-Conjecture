import Feit.TypeA4LatticeRationalFormR20
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Four integral coordinates on the actual A4 weight quotient. The last
coordinate is subtracted before descent; the inverse appends zero. The
existing discriminant and rational form are computed in these coordinates. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeCoordinatesR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20

def rawCoordinates : (Fin 5 → ℤ) →+ (Fin 4 → ℤ) where
  toFun a i := a i.castSucc - a (Fin.last 4)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp only [Pi.add_apply]; ring

theorem rawCoordinates_constant (c : ℤ) :
    rawCoordinates (constant (Fin 5) c) = 0 := by
  ext i
  change c - c = 0
  exact sub_self c

def coordinates : Character (Fin 5) →+ (Fin 4 → ℤ) :=
  QuotientAddGroup.lift _ rawCoordinates (by
    rintro _ ⟨c, rfl⟩
    exact rawCoordinates_constant c)

theorem coordinates_classOf (a : Fin 5 → ℤ) (i : Fin 4) :
    coordinates (classOf (Fin 5) a) i = a i.castSucc - a (Fin.last 4) := rfl

theorem coordinates_append_zero (a : Fin 4 → ℤ) :
    coordinates (classOf (Fin 5) (Fin.snoc a 0)) = a := by
  ext i
  simp only [coordinates_classOf, Fin.snoc_castSucc, Fin.snoc_last, sub_zero]

theorem append_zero_coordinates (x : Character (Fin 5)) :
    classOf (Fin 5) (Fin.snoc (coordinates x) 0) = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  have ha : Fin.snoc (coordinates (classOf (Fin 5) a)) 0 =
      a - constant (Fin 5) (a (Fin.last 4)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ : Fin 5 => ℤ) (coordinates (classOf (Fin 5) a)) 0 (Fin.last 4) =
        a (Fin.last 4) - a (Fin.last 4)
      rw [Fin.snoc_last, sub_self]
    · simp [coordinates_classOf, constant]
  change classOf (Fin 5) (Fin.snoc (coordinates (classOf (Fin 5) a)) 0) =
    classOf (Fin 5) a
  rw [ha, map_sub, classOf_constant, sub_zero]

/-- An actual additive equivalence, with no chosen abstract lattice basis. -/
def coordinateEquiv : Character (Fin 5) ≃+ (Fin 4 → ℤ) where
  toFun := coordinates
  invFun a := classOf (Fin 5) (Fin.snoc a 0)
  left_inv := append_zero_coordinates
  right_inv := coordinates_append_zero
  map_add' := coordinates.map_add

theorem coordinateEquiv_classOf (a : Fin 5 → ℤ) (i : Fin 4) :
    coordinateEquiv (classOf (Fin 5) a) i = a i.castSucc - a (Fin.last 4) := rfl

theorem coordinateEquiv_symm (a : Fin 4 → ℤ) :
    coordinateEquiv.symm a = classOf (Fin 5) (Fin.snoc a 0) := rfl

theorem discriminant_append_zero (a : Fin 4 → ℤ) :
    discriminant (classOf (Fin 5) (Fin.snoc a 0)) = ((∑ i, a i : ℤ) : ZMod 5) := by
  rw [discriminant_classOf, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]

theorem discriminant_coordinates (x : Character (Fin 5)) :
    discriminant x = ((∑ i, coordinates x i : ℤ) : ZMod 5) := by
  calc
    discriminant x = discriminant (classOf (Fin 5) (Fin.snoc (coordinates x) 0)) :=
      congrArg discriminant (append_zero_coordinates x).symm
    _ = _ := discriminant_append_zero (coordinates x)

theorem form_append_zero (a b : Fin 4 → ℤ) :
    form (classOf (Fin 5) (Fin.snoc a 0)) (classOf (Fin 5) (Fin.snoc b 0)) =
      (∑ i, (a i : ℚ) * (b i : ℚ)) -
        (∑ i, (a i : ℚ)) * (∑ i, (b i : ℚ)) / 5 := by
  rw [form_classOf]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Int.cast_zero, mul_zero, add_zero]

theorem form_coordinates (x y : Character (Fin 5)) :
    form x y = (∑ i, (coordinates x i : ℚ) * (coordinates y i : ℚ)) -
      (∑ i, (coordinates x i : ℚ)) * (∑ i, (coordinates y i : ℚ)) / 5 := by
  calc
    form x y = form (classOf (Fin 5) (Fin.snoc (coordinates x) 0))
        (classOf (Fin 5) (Fin.snoc (coordinates y) 0)) := by
      rw [append_zero_coordinates, append_zero_coordinates]
    _ = _ := form_append_zero (coordinates x) (coordinates y)

end Feit.TypeA4LatticeCoordinatesR20

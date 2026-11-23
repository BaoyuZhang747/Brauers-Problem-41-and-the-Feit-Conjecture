import Feit.TypeA4LatticeCoordinatesR20
import Feit.TypeA4PairGlueLatticeR20
import Feit.TypeA4CanonicalGlueR20

/-! Attach the literal eight-coordinate congruence lattice to the original
pair of A4 character quotients. The glue equation is proved equivalent to
the coordinate divisibility condition, so the existing integer basis can
be transported without an additional lattice-identification premise. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairGlueCoordinatesR20
open TypeA4LatticeCoordinatesR20 TypeA4LatticeDiscriminantR20
open TypeA4PairGlueLatticeR20

def concatenate : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) ≃+ (Fin 8 → ℤ) where
  toFun p := Fin.append p.1 p.2
  invFun c := (fun i => c (Fin.castAdd 4 i), fun i => c (Fin.natAdd 4 i))
  left_inv p := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i
  right_inv c := by
    funext i
    exact Fin.addCases_castAdd_natAdd c i
  map_add' p q := by
    funext i
    change Fin.append (p.1 + q.1) (p.2 + q.2) i =
      Fin.append p.1 p.2 i + Fin.append q.1 q.2 i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.add_apply]
    · simp only [Fin.append_right, Pi.add_apply]

def pairCoordinates : WeightPair ≃+ (Fin 8 → ℤ) :=
  (coordinateEquiv.prodCongr coordinateEquiv).trans concatenate

theorem pairCoordinates_left (x : WeightPair) (i : Fin 4) :
    pairCoordinates x (Fin.castAdd 4 i) = coordinates x.1 i :=
  Fin.append_left _ _ i

theorem pairCoordinates_right (x : WeightPair) (i : Fin 4) :
    pairCoordinates x (Fin.natAdd 4 i) = coordinates x.2 i :=
  Fin.append_right _ _ i

theorem pairCoordinates_symm_left (c : Fin 8 → ℤ) :
    (pairCoordinates.symm c).1 =
      coordinateEquiv.symm (fun i => c (Fin.castAdd 4 i)) := rfl

theorem pairCoordinates_symm_right (c : Fin 8 → ℤ) :
    (pairCoordinates.symm c).2 =
      coordinateEquiv.symm (fun i => c (Fin.natAdd 4 i)) := rfl

theorem mem_glued_iff_coordinates (x : WeightPair) :
    x ∈ glued ↔ pairCoordinates x ∈ TypeA4CanonicalGlueR20.glue := by
  rw [mem_glued, discriminant_coordinates, discriminant_coordinates,
    TypeA4CanonicalGlueR20.mem_glue_iff_sums]
  simp only [pairCoordinates_left, pairCoordinates_right]
  calc
    _ ↔ (((∑ i, coordinates x.2 i) -
        2 * ∑ i, coordinates x.1 i : ℤ) : ZMod 5) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_eq_zero]
    _ ↔ _ := ZMod.intCast_zmod_eq_zero_iff_dvd _ 5

/-- This equivalence uses the original glue preimage and its literal coordinates. -/
def glueEquiv : glued ≃+ TypeA4CanonicalGlueR20.glue where
  toFun x := ⟨pairCoordinates x.val, (mem_glued_iff_coordinates x.val).mp x.property⟩
  invFun c := ⟨pairCoordinates.symm c.val, (mem_glued_iff_coordinates _).mpr (by
    simpa only [pairCoordinates.apply_symm_apply] using c.property)⟩
  left_inv x := Subtype.ext (pairCoordinates.symm_apply_apply x.val)
  right_inv c := Subtype.ext (pairCoordinates.apply_symm_apply c.val)
  map_add' x y := Subtype.ext (pairCoordinates.map_add x.val y.val)

theorem glueEquiv_val (x : glued) :
    (glueEquiv x).val = pairCoordinates x.val := rfl

theorem glueEquiv_symm_val (c : TypeA4CanonicalGlueR20.glue) :
    (glueEquiv.symm c).val = pairCoordinates.symm c.val := rfl

/-- The explicit integral glue basis now lies on the original quotient carrier. -/
def intLinearEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] glued :=
  TypeA4CanonicalGlueR20.intLinearEquiv.trans glueEquiv.symm.toIntLinearEquiv

theorem pairCoordinates_intLinearEquiv (a : Fin 8 → ℤ) :
    pairCoordinates (intLinearEquiv a).val = TypeA4CanonicalGlueR20.synthesis a := by
  change pairCoordinates
    (pairCoordinates.symm (TypeA4CanonicalGlueR20.intLinearEquiv a).val) = _
  rw [pairCoordinates.apply_symm_apply, TypeA4CanonicalGlueR20.intLinearEquiv_apply]

theorem basis_row (i : Fin 8) :
    pairCoordinates (intLinearEquiv (Pi.single i 1)).val =
      TypeA4PairCartanCertificateR20.glueBasisRows i := by
  rw [pairCoordinates_intLinearEquiv]
  exact TypeA4CanonicalGlueR20.basis_row i

end Feit.TypeA4PairGlueCoordinatesR20

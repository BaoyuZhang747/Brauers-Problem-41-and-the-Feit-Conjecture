import Feit.TypeA4PairRootParametersR21

/-! The existing glued-lattice torus acts by actual diagonal matrix units
on the SAME Cartan-plus-root carrier. The original root basis proves this
realization faithful; no finite-group or abstract torus comparison is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusMatricesR21
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def weight (t : glued →+ Additive kˣ) : Index → kˣ
  | .inl _ => 1
  | .inr r => (t r.val).toMul

theorem weight_zero (a : Index) : weight k 0 a = 1 := by
  cases a <;> rfl

theorem weight_add (s t : glued →+ Additive kˣ) (a : Index) :
    weight k (s + t) a = weight k s a * weight k t a := by
  cases a with
  | inl j => exact (one_mul 1).symm
  | inr r => rfl

def torusUnit (t : glued →+ Additive kˣ) : (Matrix Index Index k)ˣ where
  val := Matrix.diagonal fun a => (weight k t a).val
  inv := Matrix.diagonal fun a => (weight k t a).inv
  val_inv := by simp only [Matrix.diagonal_mul_diagonal, Units.val_inv, Matrix.diagonal_one]
  inv_val := by simp only [Matrix.diagonal_mul_diagonal, Units.inv_val, Matrix.diagonal_one]

theorem torusUnit_val (t : glued →+ Additive kˣ) :
    (torusUnit k t).val = Matrix.diagonal (fun a => (weight k t a).val) := rfl

theorem torusUnit_inv (t : glued →+ Additive kˣ) :
    (torusUnit k t).inv = Matrix.diagonal (fun a => (weight k t a).inv) := rfl

theorem torusUnit_root_entry (t : glued →+ Additive kˣ) (r : Root) :
    (torusUnit k t).val (.inr r) (.inr r) = (t r.val).toMul.val :=
  Matrix.diagonal_apply_eq _ _

theorem torusUnit_cartan_entry (t : glued →+ Additive kˣ) (i : Fin 8) :
    (torusUnit k t).val (.inl i) (.inl i) = 1 :=
  Matrix.diagonal_apply_eq _ _

theorem torusUnit_zero : torusUnit k 0 = 1 := by
  apply Units.ext
  change Matrix.diagonal (fun a => (weight k 0 a).val) = 1
  simp only [weight_zero, Units.val_one, Matrix.diagonal_one]

theorem torusUnit_add (s t : glued →+ Additive kˣ) :
    torusUnit k (s + t) = torusUnit k s * torusUnit k t := by
  apply Units.ext
  change Matrix.diagonal (fun a => (weight k (s + t) a).val) =
    Matrix.diagonal (fun a => (weight k s a).val) *
      Matrix.diagonal (fun a => (weight k t a).val)
  simp only [weight_add, Units.val_mul, Matrix.diagonal_mul_diagonal]

def torusHom : Multiplicative (glued →+ Additive kˣ) →* (Matrix Index Index k)ˣ where
  toFun t := torusUnit k t.toAdd
  map_one' := torusUnit_zero k
  map_mul' s t := torusUnit_add k s.toAdd t.toAdd

theorem torusUnit_injective : Function.Injective (torusUnit k) := by
  intro s t h
  apply AddMonoidHom.toIntLinearMap_injective
  apply rootBasis.ext
  intro i
  apply Additive.toMul.injective
  apply Units.ext
  have he := congrArg (fun u : (Matrix Index Index k)ˣ =>
    u.val (.inr (basisRoot i)) (.inr (basisRoot i))) h
  change (s (rootBasis i)).toMul.val = (t (rootBasis i)).toMul.val
  exact (torusUnit_root_entry k s (basisRoot i)).symm.trans
    (he.trans (torusUnit_root_entry k t (basisRoot i)))

theorem torusHom_injective : Function.Injective (torusHom k) := by
  intro s t h
  apply Multiplicative.toAdd.injective
  exact torusUnit_injective k h

end Feit.TypeA4PairTorusMatricesR21

import Feit.TwistedAveraging

/-!
# Realizing an actual projective system as a twisted-algebra action

The universal algebra homomorphism is constructed coefficient by coefficient;
its multiplication law is proved from the given projective multiplication law.
The target may be an actual algebra of linear operators in any dimension.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains
open scoped BigOperators

variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

theorem coordinate_basisElement (x : P) :
    (coordinateEquiv f hf hn).symm (basisElement f hf hn x) = Pi.single x 1 := by
  funext y
  change regular f x y 1 = (Pi.single x (1 : K) : P → K) y
  simp [regular, hn.2, Pi.single_apply, eq_comm]

variable {B : Type*} [Ring B] [Algebra K B] (T : P → B)

def realiseLinear : algebra f hf hn →ₗ[K] B where
  toFun a := ∑ x, (coordinateEquiv f hf hn).symm a x • T x
  map_add' a b := by simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [map_smul, Finset.smul_sum, smul_smul]

@[simp] theorem realiseLinear_basis (x : P) :
    realiseLinear f hf hn T (basisElement f hf hn x) = T x := by
  change (∑ y, (coordinateEquiv f hf hn).symm (basisElement f hf hn x) y • T y) = _
  rw [coordinate_basisElement]
  simp [Pi.single_apply]

theorem realiseLinear_one (h1 : T 1 = 1) : realiseLinear f hf hn T 1 = 1 := by
  rw [← basisElement_one f hf hn, realiseLinear_basis, h1]

theorem realiseLinear_mul
    (hT : ∀ x y, T x * T y = (f x y : K) • T (x * y))
    (a b : algebra f hf hn) :
    realiseLinear f hf hn T (a * b) =
      realiseLinear f hf hn T a * realiseLinear f hf hn T b := by
  obtain ⟨v, rfl⟩ := element_surjective f hf hn a
  obtain ⟨w, rfl⟩ := element_surjective f hf hn b
  rw [element_eq_sum_basis f hf hn v, element_eq_sum_basis f hf hn w]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, map_sum, map_smul, basisElement_mul,
    realiseLinear_basis, hT, smul_smul]

/-- The actual algebra homomorphism afforded by the projective operator system. -/
def realiseAlgHom (h1 : T 1 = 1)
    (hT : ∀ x y, T x * T y = (f x y : K) • T (x * y)) :
    algebra f hf hn →ₐ[K] B where
  __ := realiseLinear f hf hn T
  map_zero' := (realiseLinear f hf hn T).map_zero
  map_one' := realiseLinear_one f hf hn T h1
  map_mul' := realiseLinear_mul f hf hn T hT
  commutes' r := by
    change realiseLinear f hf hn T (algebraMap K (algebra f hf hn) r) = algebraMap K B r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, realiseLinear_one f hf hn T h1,
      Algebra.algebraMap_eq_smul_one]

@[simp] theorem realiseAlgHom_basis (h1 : T 1 = 1)
    (hT : ∀ x y, T x * T y = (f x y : K) • T (x * y)) (x : P) :
    realiseAlgHom f hf hn T h1 hT (basisElement f hf hn x) = T x :=
  realiseLinear_basis f hf hn T x

end Feit.TwistedGroupAlgebra

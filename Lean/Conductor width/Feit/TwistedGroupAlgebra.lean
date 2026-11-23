import Feit.ProjectiveObstruction
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# A faithful finite twisted group algebra

The regular matrices are defined entry by entry. Their multiplication law
is proved from the scalar cocycle identity. Their coefficient span is an
actual matrix subalgebra, so associativity is inherited from matrix
multiplication after closure is proved. No representation-degree formula,
semisimplicity or center description is assumed.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains
open scoped BigOperators

variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]

/-- The actual left regular matrix of a twisted basis element. -/
def regular (f : P → P → Kˣ) (x : P) : Matrix P P K :=
  fun i j => if i = x * j then (f x j : K) else 0

theorem regular_mul (f : P → P → Kˣ) (hf : IsTwoCocycle f) (x y : P) :
    regular f x * regular f y = (f x y : K) • regular f (x * y) := by
  ext i j
  simp only [regular, Matrix.mul_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = x * (y * j)
  · simp only [h, mul_assoc, if_true]
    simpa only [Units.val_mul, mul_comm] using
      congrArg (fun u : Kˣ => (u : K)) (hf x y j).symm
  · simp only [mul_assoc, h, if_false, zero_mul]

omit [Fintype P] in
theorem regular_one (f : P → P → Kˣ) (hn : IsNormalized f) :
    regular f 1 = 1 := by
  ext i j
  simp [regular, hn.1, Matrix.one_apply]

/-- Coefficients in the twisted basis, encoded as actual matrices. -/
def encode (f : P → P → Kˣ) (a : P → K) : Matrix P P K :=
  ∑ x : P, a x • regular f x

theorem encode_apply (f : P → P → Kˣ) (a : P → K) (i j : P) :
    encode f a i j = a (i * j⁻¹) * (f (i * j⁻¹) j : K) := by
  simp only [encode, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, regular, mul_ite,
    mul_zero]
  have he (x : P) : i = x * j ↔ x = i * j⁻¹ := by
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]

@[simp] theorem encode_first_column (f : P → P → Kˣ) (hn : IsNormalized f)
    (a : P → K) (x : P) : encode f a x 1 = a x := by
  rw [encode_apply]
  simp [hn.2]

theorem encode_injective (f : P → P → Kˣ) (hn : IsNormalized f) :
    Function.Injective (encode f) := by
  intro a b h
  funext x
  simpa only [encode_first_column f hn] using congrArg (fun M : Matrix P P K => M x 1) h

def encodeLinear (f : P → P → Kˣ) : (P → K) →ₗ[K] Matrix P P K where
  toFun := encode f
  map_add' a b := by simp [encode, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [encode, Finset.smul_sum, smul_smul]

theorem regular_mem_range (f : P → P → Kˣ) (x : P) :
    regular f x ∈ (encodeLinear f).range := by
  refine ⟨Pi.single x 1, ?_⟩
  change encode f (Pi.single x 1) = regular f x
  simp [encode, Pi.single_apply]

theorem range_mul_mem (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    {A B : Matrix P P K} (hA : A ∈ (encodeLinear f).range)
    (hB : B ∈ (encodeLinear f).range) : A * B ∈ (encodeLinear f).range := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  change encode f a * encode f b ∈ _
  simp only [encode, Finset.sum_mul, Finset.mul_sum]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro y _
  rw [Matrix.smul_mul, Matrix.mul_smul, regular_mul f hf, smul_smul, smul_smul]
  exact (encodeLinear f).range.smul_mem _ (regular_mem_range f (y * x))

/-- A genuine associative unital K-algebra with the proved twisted basis law. -/
def algebra (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) :
    Subalgebra K (Matrix P P K) where
  carrier := (encodeLinear f).range
  zero_mem' := (encodeLinear f).range.zero_mem
  add_mem' := (encodeLinear f).range.add_mem
  mul_mem' := range_mul_mem f hf
  one_mem' := by rw [← regular_one f hn]; exact regular_mem_range f 1
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← regular_one f hn]
    exact (encodeLinear f).range.smul_mem r (regular_mem_range f 1)

def element (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
    (a : P → K) : algebra f hf hn := ⟨encode f a, ⟨a, rfl⟩⟩

def basisElement (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
    (x : P) : algebra f hf hn := ⟨regular f x, regular_mem_range f x⟩

theorem element_surjective (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) : Function.Surjective (element f hf hn) := by
  rintro ⟨A, a, ha⟩
  exact ⟨a, Subtype.ext ha⟩

theorem element_injective (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) : Function.Injective (element f hf hn) := by
  intro a b h
  exact encode_injective f hn (congrArg Subtype.val h)

/-- Every algebra element has unique actual coefficients in the regular basis. -/
def coordinateEquiv (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) :
    (P → K) ≃ₗ[K] algebra f hf hn where
  toFun := element f hf hn
  invFun A x := A.val x 1
  left_inv a := by funext x; exact encode_first_column f hn a x
  right_inv A := by
    obtain ⟨a, rfl⟩ := element_surjective f hf hn A
    apply congrArg (element f hf hn)
    funext x
    exact encode_first_column f hn a x
  map_add' a b := Subtype.ext ((encodeLinear f).map_add a b)
  map_smul' r a := Subtype.ext ((encodeLinear f).map_smul r a)

@[simp] theorem basisElement_mul (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) (x y : P) :
    basisElement f hf hn x * basisElement f hf hn y =
      (f x y : K) • basisElement f hf hn (x * y) :=
  Subtype.ext (regular_mul f hf x y)

end Feit.TwistedGroupAlgebra

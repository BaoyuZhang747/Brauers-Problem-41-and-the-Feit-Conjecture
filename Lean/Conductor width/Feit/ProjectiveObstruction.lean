import Feit.ProjectiveCochains

/-!
# Concrete scalar obstruction algebra for the abelian two-group detector

Source: `parts/abelian_two_detector.tex`, the argument with the commutator
bicharacter and one-dimensional projective representations. The statements
below hold over any field and do not assume a twisted-algebra degree formula,
semisimplicity, a modular Clifford correspondence, or an extension theorem.
-/

namespace Feit.ProjectiveObstruction

open ProjectiveCochains

variable {Q K : Type*} [Monoid Q] [Field K]

/-- A literal factor set is trivialized by an actual unit-valued cochain. -/
def IsCoboundary (f : Q → Q → Kˣ) : Prop :=
  ∃ b : Q → Kˣ, f = coboundary b

section OneDimension

variable {ι : Type*} [Unique ι] [Fintype ι] [DecidableEq ι]

/-- The sole entry of an invertible one-dimensional matrix is a field unit;
its inverse is the sole entry of the actual inverse matrix. -/
def oneDimensionalScalar (P : (Matrix ι ι K)ˣ) : Kˣ where
  val := (P : Matrix ι ι K) default default
  inv := (↑P⁻¹ : Matrix ι ι K) default default
  val_inv := by
    have h := congrArg (fun M : Matrix ι ι K => M default default) P.val_inv
    simpa [Matrix.mul_apply] using h
  inv_val := by
    have h := congrArg (fun M : Matrix ι ι K => M default default) P.inv_val
    simpa [Matrix.mul_apply] using h

/-- The actual multiplication of the one-dimensional matrices gives the
cochain equation, rather than assuming that equation as obstruction data. -/
theorem coboundary_of_one_dimensional_matrix_factor
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K))) :
    f = coboundary (fun q => oneDimensionalScalar (P q)) := by
  funext q r
  symm
  apply (div_eq_iff_eq_mul).mpr
  apply Units.ext
  have h := congrArg (fun M : Matrix ι ι K => M default default) (hP q r)
  simpa [oneDimensionalScalar, Matrix.mul_apply, smul_eq_mul] using h

theorem isCoboundary_of_one_dimensional_matrix_factor
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K))) : IsCoboundary f :=
  ⟨fun q => oneDimensionalScalar (P q), coboundary_of_one_dimensional_matrix_factor f P hP⟩

/-- A nontrivial scalar obstruction excludes every actual one-dimensional
projective matrix system having that factor. No degree-parity claim is used. -/
theorem no_one_dimensional_matrix_factor
    (f : Q → Q → Kˣ) (hf : ¬ IsCoboundary f) (P : Q → (Matrix ι ι K)ˣ) :
    ¬ HasMatrixFactor f (fun q => (P q : Matrix ι ι K)) :=
  fun hP => hf (isCoboundary_of_one_dimensional_matrix_factor f P hP)

end OneDimension

section Abelian

variable {P : Type*} [CommGroup P]

/-- The literal commutator scalar of a factor set on an abelian group. -/
def commutatorFactor (f : P → P → Kˣ) (x y : P) : Kˣ := f x y / f y x

omit [CommGroup P] in
@[simp] theorem commutatorFactor_self (f : P → P → Kˣ) (x : P) :
    commutatorFactor f x x = 1 := by simp [commutatorFactor]

omit [CommGroup P] in
theorem commutatorFactor_swap (f : P → P → Kˣ) (x y : P) :
    commutatorFactor f y x = (commutatorFactor f x y)⁻¹ := by
  simp [commutatorFactor]

/-- The cocycle identity forces multiplicativity in the first argument. -/
theorem commutatorFactor_mul_left (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (x y z : P) :
    commutatorFactor f (x * y) z = commutatorFactor f x z * commutatorFactor f y z := by
  have hxy : f (x * y) z = f y z * f x (y * z) / f x y := by
    apply (eq_div_iff_mul_eq').mpr
    simpa only [mul_comm] using hf x y z
  have hzxy : f z (x * y) = f z x * f (z * x) y / f x y := by
    apply (eq_div_iff_mul_eq').mpr
    simpa only [mul_comm] using (hf z x y).symm
  have hxzy : f x (y * z) = f x z * f (x * z) y / f z y := by
    apply (eq_div_iff_mul_eq').mpr
    simpa only [mul_comm] using (hf x z y).symm
  simp only [commutatorFactor, hxy, hzxy, div_div_div_cancel_right, hxzy]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem commutatorFactor_mul_right (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (x y z : P) :
    commutatorFactor f x (y * z) = commutatorFactor f x y * commutatorFactor f x z := by
  rw [commutatorFactor_swap f (y * z) x, commutatorFactor_mul_left f hf,
    mul_inv, ← commutatorFactor_swap f y x, ← commutatorFactor_swap f z x]

@[simp] theorem commutatorFactor_one_left (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (x : P) : commutatorFactor f 1 x = 1 := by
  have h := commutatorFactor_mul_left f hf 1 1 x
  simp only [one_mul] at h
  have h' : commutatorFactor f 1 x * 1 =
      commutatorFactor f 1 x * commutatorFactor f 1 x := by simpa using h
  exact (mul_left_cancel h').symm

@[simp] theorem commutatorFactor_one_right (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (x : P) : commutatorFactor f x 1 = 1 := by
  rw [commutatorFactor_swap, commutatorFactor_one_left f hf, inv_one]

/-- Each argument of the commutator is an actual homomorphism. -/
def commutatorHomLeft (f : P → P → Kˣ) (hf : IsTwoCocycle f) (y : P) : P →* Kˣ where
  toFun x := commutatorFactor f x y
  map_one' := commutatorFactor_one_left f hf y
  map_mul' x z := commutatorFactor_mul_left f hf x z y

def commutatorHomRight (f : P → P → Kˣ) (hf : IsTwoCocycle f) (x : P) : P →* Kˣ where
  toFun y := commutatorFactor f x y
  map_one' := commutatorFactor_one_right f hf x
  map_mul' y z := commutatorFactor_mul_right f hf x y z

/-- The actual radical subgroup is the intersection of the character kernels. -/
def radical (f : P → P → Kˣ) (hf : IsTwoCocycle f) : Subgroup P :=
  ⨅ y : P, (commutatorHomLeft f hf y).ker

@[simp] theorem mem_radical (f : P → P → Kˣ) (hf : IsTwoCocycle f) (x : P) :
    x ∈ radical f hf ↔ ∀ y, commutatorFactor f x y = 1 := by
  simp [radical, commutatorHomLeft]

/-- Trivializing the actual factor makes every commutator scalar trivial. -/
theorem commutatorFactor_of_coboundary (b : P → Kˣ) (x y : P) :
    commutatorFactor (coboundary b) x y = 1 := by
  simp [commutatorFactor, coboundary, mul_comm]

theorem radical_eq_top_of_isCoboundary
    (f : P → P → Kˣ) (hf : IsTwoCocycle f) (h : IsCoboundary f) : radical f hf = ⊤ := by
  obtain ⟨b, rfl⟩ := h
  ext x
  simp [commutatorFactor_of_coboundary]

end Abelian
end Feit.ProjectiveObstruction

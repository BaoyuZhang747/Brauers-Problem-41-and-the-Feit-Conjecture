import Feit.PositiveMatrixSemisimplicityR2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The positive weighted regular representation. A genuine finite basis is
rescaled by the inverse square roots of its positive weights. The literal
weighted coefficient identity makes the actual generator matrices symmetric.
Algebraic generation then proves closure of the faithful regular image under
adjoints; semisimplicity follows from the checked positive matrix theorem.

The coefficient identity and genuine basis are auxiliary inputs in this module.
The Coxeter specialization derives that identity from ascent/descent formulas.
-/

noncomputable section
namespace Feit.WeightedRegularSemisimplicityR2

variable {A W ι : Type*} [Ring A] [Algebra ℝ A] [Fintype W] [DecidableEq W]

def inverseSqrtUnit (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) (w : W) : ℝˣ :=
  (Units.mk0 (Real.sqrt (weight w)) (ne_of_gt (Real.sqrt_pos.mpr (hpos w))))⁻¹

def rescaledBasis (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) : Module.Basis W ℝ A :=
  b.unitsSMul (inverseSqrtUnit weight hpos)

omit [Fintype W] [DecidableEq W] in
theorem rescaledBasis_apply (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) (w : W) :
    rescaledBasis b weight hpos w = (Real.sqrt (weight w))⁻¹ • b w := by
  simp [rescaledBasis, Module.Basis.unitsSMul_apply, inverseSqrtUnit, Units.smul_def]

omit [Fintype W] [DecidableEq W] in
theorem rescaledBasis_repr (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) (x : A) (w : W) :
    (rescaledBasis b weight hpos).repr x w = Real.sqrt (weight w) * b.repr x w := by
  simp [rescaledBasis, Module.Basis.repr_unitsSMul, inverseSqrtUnit, Units.smul_def]

def regularMatrix (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) : A →ₐ[ℝ] Matrix W W ℝ :=
  Algebra.leftMulMatrix (rescaledBasis b weight hpos)

theorem regularMatrix_injective (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) :
    Function.Injective (regularMatrix b weight hpos) :=
  Algebra.leftMulMatrix_injective _

theorem regularMatrix_apply (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) (x : A) (u v : W) :
    regularMatrix b weight hpos x u v =
      Real.sqrt (weight u) * ((Real.sqrt (weight v))⁻¹ * b.repr (x * b v) u) := by
  rw [regularMatrix, Algebra.leftMulMatrix_eq_repr_mul, rescaledBasis_apply,
    rescaledBasis_repr, mul_smul_comm, map_smul]
  rfl

theorem regularMatrix_selfAdjoint (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) (x : A)
    (hbalance : ∀ u v, weight u * b.repr (x * b v) u =
      weight v * b.repr (x * b u) v) :
    star (regularMatrix b weight hpos x) = regularMatrix b weight hpos x := by
  ext u v
  change regularMatrix b weight hpos x v u = regularMatrix b weight hpos x u v
  rw [regularMatrix_apply, regularMatrix_apply]
  have hu : Real.sqrt (weight u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos u))
  have hv : Real.sqrt (weight v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos v))
  apply (mul_left_cancel₀ (mul_ne_zero hu hv))
  calc
    _ = (Real.sqrt (weight v)) ^ 2 * b.repr (x * b u) v := by field_simp
    _ = weight v * b.repr (x * b u) v := by rw [Real.sq_sqrt (hpos v).le]
    _ = weight u * b.repr (x * b v) u := (hbalance u v).symm
    _ = (Real.sqrt (weight u)) ^ 2 * b.repr (x * b v) u := by rw [Real.sq_sqrt (hpos u).le]
    _ = _ := by field_simp

/-- The actual generated image is adjoint-closed, not an assumed star image. -/
theorem star_mem_range_of_generators (f : A →ₐ[ℝ] Matrix W W ℝ) (g : ι → A)
    (hgen : Algebra.adjoin ℝ (Set.range g) = ⊤)
    (hself : ∀ i, star (f (g i)) = f (g i)) (x : A) : star (f x) ∈ f.range := by
  have hx : x ∈ Algebra.adjoin ℝ (Set.range g) := by rw [hgen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hself]
    exact ⟨g i, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes]
    simpa only [Algebra.algebraMap_eq_smul_one,
      star_smul, star_trivial, star_one] using f.range.algebraMap_mem r
  | add x y hx hy ihx ihy =>
    simpa only [map_add, star_add] using f.range.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    simpa only [map_mul, star_mul] using f.range.mul_mem ihy ihx

theorem isSemisimple_of_weighted_generators (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w) (g : ι → A)
    (hgen : Algebra.adjoin ℝ (Set.range g) = ⊤)
    (hbalance : ∀ i u v, weight u * b.repr (g i * b v) u =
      weight v * b.repr (g i * b u) v) : IsSemisimpleRing A := by
  let f := regularMatrix b weight hpos
  have hstar : ∀ x : A, star (f x) ∈ f.range :=
    star_mem_range_of_generators f g hgen fun i =>
      regularMatrix_selfAdjoint b weight hpos (g i) (hbalance i)
  let S : StarSubalgebra ℝ (Matrix W W ℝ) :=
    { f.range with star_mem' := by rintro _ ⟨x, rfl⟩; exact hstar x }
  have : IsSemisimpleRing f.range :=
    PositiveMatrixSemisimplicityR2.starSubalgebra_isSemisimple S
  exact (AlgEquiv.ofInjective f (regularMatrix_injective b weight hpos)).symm.toRingEquiv.isSemisimpleRing

end Feit.WeightedRegularSemisimplicityR2

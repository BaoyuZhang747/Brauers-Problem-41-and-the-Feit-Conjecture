import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Intertwining

/-!
# Scalar extension of finite intertwining equations

The coefficients of both matrix systems are assumed to be given over the
smaller field. Scalar extension of the actual simultaneous linear equations
is an isomorphism on their solution spaces. This does not assert that a
complex representation can be realised over its character value field.
-/

noncomputable section

open scoped TensorProduct BigOperators

namespace Feit

section KernelTransport

variable {L V W V' W' : Type*} [Field L]
  [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
  [AddCommGroup V'] [Module L V'] [AddCommGroup W'] [Module L W']

/-- A commuting square of linear isomorphisms identifies the actual kernels. -/
def kernelEquivOfCommuting (f : V →ₗ[L] W) (g : V' →ₗ[L] W')
    (eV : V ≃ₗ[L] V') (eW : W ≃ₗ[L] W')
    (h : ∀ x, eW (f x) = g (eV x)) : f.ker ≃ₗ[L] g.ker :=
  eV.ofSubmodules f.ker g.ker (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change g (eV x) = 0
      rw [← h, show f x = 0 from hx, map_zero]
    · intro hy
      refine ⟨eV.symm y, ?_, eV.apply_symm_apply y⟩
      change f (eV.symm y) = 0
      apply eW.injective
      rw [h, eV.apply_symm_apply, map_zero]
      exact hy)

end KernelTransport

section FiniteEquations

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {m n : Type*} [Fintype m] [Fintype n]

local instance : DecidableEq m := Classical.decEq _
local instance : DecidableEq n := Classical.decEq _

/-- Entrywise scalar extension commutes with the two finite equation maps
as soon as it commutes on vectors with coefficients in the smaller field. -/
theorem finiteEquations_baseChange_commute
    (f : (n → K) →ₗ[K] (m → K)) (g : (n → L) →ₗ[L] (m → L))
    (h : ∀ x, g (fun j => algebraMap K L (x j)) =
      fun i => algebraMap K L (f x i))
    (x : L ⊗[K] (n → K)) :
    TensorProduct.piScalarRight K L L m (f.baseChange L x) =
      g (TensorProduct.piScalarRight K L L n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp only [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul]
      have hx : (fun j => x j • a) = a • (fun j => algebraMap K L (x j)) := by
        ext j
        simp [Algebra.smul_def, mul_comm]
      rw [hx, map_smul, h]
      ext i
      simp [Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical scalar extension isomorphism for a finite homogeneous
linear system whose coefficients are mapped from `K` to `L`. -/
def finiteEquationsKernelBaseChangeEquiv
    (f : (n → K) →ₗ[K] (m → K)) (g : (n → L) →ₗ[L] (m → L))
    (h : ∀ x, g (fun j => algebraMap K L (x j)) =
      fun i => algebraMap K L (f x i)) :
    L ⊗[K] f.ker ≃ₗ[L] g.ker :=
  (f.tensorKerEquiv L L).trans
    (kernelEquivOfCommuting (f.baseChange L) g
      (TensorProduct.piScalarRight K L L n)
      (TensorProduct.piScalarRight K L L m)
      (finiteEquations_baseChange_commute f g h))

/-- The dimension of a finite solution space is unchanged by a field extension. -/
theorem finrank_finiteEquations_ker
    (f : (n → K) →ₗ[K] (m → K)) (g : (n → L) →ₗ[L] (m → L))
    (h : ∀ x, g (fun j => algebraMap K L (x j)) =
      fun i => algebraMap K L (f x i)) :
    Module.finrank L g.ker = Module.finrank K f.ker := by
  rw [← (finiteEquationsKernelBaseChangeEquiv f g h).finrank_eq,
    Module.finrank_baseChange]

end FiniteEquations

section IntertwinerEquations

variable {K : Type*} [Field K] {G m n : Type*} [Fintype m] [Fintype n]

/-- The simultaneous equations `T R(g) - S(g) T`, written in finite
coordinates. The systems need not be representations for the linear algebra. -/
def intertwinerEquations (R : G → Matrix m m K) (S : G → Matrix n n K) :
    ((n × m) → K) →ₗ[K] ((G × n × m) → K) where
  toFun t p :=
    (∑ j, t (p.2.1, j) * R p.1 j p.2.2) -
      ∑ j, S p.1 p.2.1 j * t (j, p.2.2)
  map_add' x y := by
    ext p
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum,
      mul_left_comm (S p.1 p.2.1 _) a]
    ring

/-- Its kernel is exactly the literal matrix intertwining condition. -/
theorem mem_ker_intertwinerEquations_iff
    (R : G → Matrix m m K) (S : G → Matrix n n K) (t : (n × m) → K) :
    t ∈ (intertwinerEquations R S).ker ↔
      ∀ g, Matrix.of (fun i j => t (i, j)) * R g =
        S g * Matrix.of (fun i j => t (i, j)) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h g
    ext i j
    exact sub_eq_zero.mp (congrFun h (g, i, j))
  · intro h
    funext p
    exact sub_eq_zero.mpr (congrFun (congrFun (h p.1) p.2.1) p.2.2)

variable {L : Type*} [Field L] [Algebra K L]

/-- Mapping coefficients commutes with the actual intertwining equations. -/
theorem intertwinerEquations_map
    (R : G → Matrix m m K) (S : G → Matrix n n K) (t : (n × m) → K) :
    intertwinerEquations (fun g => (R g).map (algebraMap K L))
        (fun g => (S g).map (algebraMap K L)) (fun p => algebraMap K L (t p)) =
      fun p => algebraMap K L (intertwinerEquations R S t p) := by
  ext p
  simp [intertwinerEquations, map_sub, map_sum, map_mul]

/-- Canonical scalar extension of the simultaneous matrix solution space. -/
def intertwinerEquationsBaseChangeEquiv [Fintype G]
    (R : G → Matrix m m K) (S : G → Matrix n n K) :
    L ⊗[K] (intertwinerEquations R S).ker ≃ₗ[L]
      (intertwinerEquations (fun g => (R g).map (algebraMap K L))
        (fun g => (S g).map (algebraMap K L))).ker :=
  finiteEquationsKernelBaseChangeEquiv _ _ (intertwinerEquations_map R S)

/-- Field extension preserves the number of independent intertwining matrices. -/
theorem finrank_intertwinerEquations_ker [Fintype G]
    (R : G → Matrix m m K) (S : G → Matrix n n K) :
    Module.finrank L
        (intertwinerEquations (fun g => (R g).map (algebraMap K L))
          (fun g => (S g).map (algebraMap K L))).ker =
      Module.finrank K (intertwinerEquations R S).ker :=
  finrank_finiteEquations_ker _ _ (intertwinerEquations_map R S)

end IntertwinerEquations

section Representations

variable {K L G m n : Type*} [Field K] [Field L] [Monoid G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Entrywise scalar extension of a representation already given by matrices
over the smaller field. -/
def coordinateScalarExtension (φ : K →+* L)
    (ρ : Representation K G (m → K)) : Representation L G (m → L) where
  toFun g := Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map φ)
  map_one' := by
    simp only [map_one, LinearMap.toMatrix'_one,
      Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    simp only [map_mul, LinearMap.toMatrix'_mul, Matrix.map_mul, Matrix.toLin'_mul]
    rfl

@[simp]
theorem toMatrix_coordinateScalarExtension (φ : K →+* L)
    (ρ : Representation K G (m → K)) (g : G) :
    LinearMap.toMatrix' (coordinateScalarExtension φ ρ g) =
      (LinearMap.toMatrix' (ρ g)).map φ :=
  LinearMap.toMatrix'_toLin' _

/-- Intertwining maps and the solutions of their literal matrix equations
are linearly equivalent. -/
def intertwiningMapEquivEquationsKer
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K)) :
    Representation.IntertwiningMap ρ σ ≃ₗ[K]
      (intertwinerEquations (fun g => LinearMap.toMatrix' (ρ g))
        (fun g => LinearMap.toMatrix' (σ g))).ker where
  toFun f := ⟨fun p => LinearMap.toMatrix' f.toLinearMap p.1 p.2, by
    apply (mem_ker_intertwinerEquations_iff _ _ _).mpr
    intro g
    change LinearMap.toMatrix' f.toLinearMap * LinearMap.toMatrix' (ρ g) =
      LinearMap.toMatrix' (σ g) * LinearMap.toMatrix' f.toLinearMap
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, f.isIntertwining']⟩
  invFun t :=
    { toLinearMap := Matrix.toLin' (Matrix.of fun i j => t.val (i, j))
      isIntertwining' g := by
        apply LinearMap.toMatrix'.injective
        rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
          LinearMap.toMatrix'_toLin']
        exact (mem_ker_intertwinerEquations_iff _ _ _).mp t.property g }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    exact Matrix.toLin'_toMatrix' f.toLinearMap
  right_inv t := by
    apply Subtype.ext
    funext p
    exact congrFun (congrFun (LinearMap.toMatrix'_toLin'
      (Matrix.of fun i j => t.val (i, j))) p.1) p.2
  map_add' f h := by
    apply Subtype.ext
    funext p
    simp
  map_smul' a f := by
    apply Subtype.ext
    funext p
    simp

variable [Fintype G] [Algebra K L]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical extension of scalars on the actual intertwining space is
an isomorphism. All three maps in the construction use the given coordinates. -/
def intertwiningMapScalarExtensionEquiv
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K)) :
    L ⊗[K] Representation.IntertwiningMap ρ σ ≃ₗ[L]
      Representation.IntertwiningMap
        (coordinateScalarExtension (algebraMap K L) ρ)
        (coordinateScalarExtension (algebraMap K L) σ) := by
  let e₁ := (intertwiningMapEquivEquationsKer ρ σ).baseChange K L _ _
  let e₂ := intertwinerEquationsBaseChangeEquiv (L := L)
    (fun g => LinearMap.toMatrix' (ρ g))
    (fun g => LinearMap.toMatrix' (σ g))
  let e₃ :
      (intertwinerEquations
        (fun g => (LinearMap.toMatrix' (ρ g)).map (algebraMap K L))
        (fun g => (LinearMap.toMatrix' (σ g)).map (algebraMap K L))).ker ≃ₗ[L]
      Representation.IntertwiningMap
        (coordinateScalarExtension (algebraMap K L) ρ)
        (coordinateScalarExtension (algebraMap K L) σ) := by
    have hρ : (fun g => LinearMap.toMatrix'
        (coordinateScalarExtension (algebraMap K L) ρ g)) =
        fun g => (LinearMap.toMatrix' (ρ g)).map (algebraMap K L) :=
      funext fun g => toMatrix_coordinateScalarExtension _ _ g
    have hσ : (fun g => LinearMap.toMatrix'
        (coordinateScalarExtension (algebraMap K L) σ g)) =
        fun g => (LinearMap.toMatrix' (σ g)).map (algebraMap K L) :=
      funext fun g => toMatrix_coordinateScalarExtension _ _ g
    have E := (intertwiningMapEquivEquationsKer
      (coordinateScalarExtension (algebraMap K L) ρ)
      (coordinateScalarExtension (algebraMap K L) σ)).symm
    rw [hρ, hσ] at E
    exact E
  exact e₁.trans (e₂.trans e₃)

/-- The actual finite-group Hom space has the same dimension after extending
all representation matrices along the field embedding. -/
theorem finrank_intertwiningMap_scalarExtension
    (ρ : Representation K G (m → K)) (σ : Representation K G (n → K)) :
    Module.finrank L (Representation.IntertwiningMap
        (coordinateScalarExtension (algebraMap K L) ρ)
        (coordinateScalarExtension (algebraMap K L) σ)) =
      Module.finrank K (Representation.IntertwiningMap ρ σ) := by
  rw [← (intertwiningMapScalarExtensionEquiv (L := L) ρ σ).finrank_eq,
    Module.finrank_baseChange]

omit [Algebra K L] in
/-- The same dimension identity with an explicitly supplied field embedding,
in particular an embedding into the complex numbers. -/
theorem finrank_intertwiningMap_map
    (φ : K →+* L) (ρ : Representation K G (m → K))
    (σ : Representation K G (n → K)) :
    Module.finrank L (Representation.IntertwiningMap
        (coordinateScalarExtension φ ρ) (coordinateScalarExtension φ σ)) =
      Module.finrank K (Representation.IntertwiningMap ρ σ) := by
  let := φ.toAlgebra
  exact finrank_intertwiningMap_scalarExtension ρ σ

end Representations

end Feit

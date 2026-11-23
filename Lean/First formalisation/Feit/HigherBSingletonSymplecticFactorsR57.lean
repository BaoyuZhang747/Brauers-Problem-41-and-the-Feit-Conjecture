import Feit.HigherBSingletonSymplecticFieldR57
import Feit.DiagonalEigenblockFactorsR6

/-! The centralizer of the SAME literal dual involution splits into its two
paired-form stabilizers. The retained diagonal-centralizer equivalence supplies
the actual block units; preserving the original form supplies their symplectic
membership. Zero-sized positive blocks are allowed. Coefficient compatibility is
literal on entries. Original rational-form/basis and unipotent/Jordan/series/
Spin/trace interpretation remain separate; no character classification is used. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups Classical
namespace Feit.HigherBSingletonSymplecticFactorsR57
open Matrix HigherBSingletonDualSymplecticR56 HigherBSingletonSymplecticFieldR57

variable (K : Type) [Field K] (u v : ℕ)

private abbrev sizes (s : Bool) : ℕ := if s then 2*v else 2*u
private def signs (s : Bool) : Kˣ := if s then -1 else 1

private theorem signs_injective (h2 : (2 : K) ≠ 0) : Function.Injective (signs K) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have he : (1 : K) = -1 := congrArg (fun z : Kˣ => (z : K)) h
    exfalso
    apply h2
    linear_combination he
  · have he : (-1 : K) = 1 := congrArg (fun z : Kˣ => (z : K)) h
    exfalso
    apply h2
    linear_combination -he
  · rfl

/-- The exact paired form on each of the two original eigenspaces. -/
def factorForm (s : Bool) : Matrix (Fin (sizes u v s)) (Fin (sizes u v s)) K :=
  match s with
  | false => pairedForm K u
  | true => pairedForm K v

/-- The actual form stabilizer on one original eigenspace. -/
def factorGroup (s : Bool) : Subgroup (GL (Fin (sizes u v s)) K) where
  carrier := {g | g.valᵀ * factorForm K u v s * g.val = factorForm K u v s}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (g.val*h.val)ᵀ * factorForm K u v s * (g.val*h.val) = _
    calc
      _ = h.valᵀ * (g.valᵀ * factorForm K u v s * g.val) * h.val := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = factorForm K u v s := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    change g.invᵀ * factorForm K u v s * g.inv = _
    calc
      _ = g.invᵀ * (g.valᵀ * factorForm K u v s * g.val) * g.inv :=
        congrArg (fun A => g.invᵀ * A * g.inv) hg.symm
      _ = (g.val*g.inv)ᵀ * factorForm K u v s * (g.val*g.inv) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = factorForm K u v s := by rw [g.val_inv]; simp

private theorem form_blocks :
    form K u v = Matrix.blockDiagonal' (factorForm K u v) := rfl

private theorem parameter_diagonal :
    representation K u v (originalParameter K u v) =
      DiagonalEigenblockFactorsR6.matrix K Bool (sizes u v) (signs K) := by
  apply Units.ext
  change HigherBSingletonUnequalRestrictionR56.parameter K u v =
    Matrix.diagonal (fun i : Index u v => (signs K i.1 : K))
  unfold HigherBSingletonUnequalRestrictionR56.parameter
  simp_rw [Matrix.smul_one_eq_diagonal]
  rw [Matrix.blockDiagonal'_diagonal]
  congr 1
  funext ⟨s,i⟩
  cases s <;> rfl

private def toGLCentralizer :
    Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)) →*
      DiagonalEigenblockFactorsR6.centralizer K Bool (sizes u v) (signs K) where
  toFun g := ⟨g.val.val, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have he := congrArg (representation K u v)
      (Subgroup.mem_centralizer_singleton_iff.mp g.property)
    simp only [map_mul, parameter_diagonal] at he
    change g.val.val * DiagonalEigenblockFactorsR6.matrix K Bool (sizes u v) (signs K) =
      DiagonalEigenblockFactorsR6.matrix K Bool (sizes u v) (signs K) * g.val.val at he
    exact he⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def blockUnits (h2 : (2 : K) ≠ 0) :=
  (DiagonalEigenblockFactorsR6.factorsHom K Bool (sizes u v) (signs K) (signs_injective K h2)).comp
    (toGLCentralizer K u v)

private theorem blockUnits_mem (h2 : (2 : K) ≠ 0)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)))
    (s : Bool) : blockUnits K u v h2 g s ∈ factorGroup K u v s := by
  have hr := DiagonalEigenblockFactorsR6.reconstruct K Bool (sizes u v) (signs K)
    (signs_injective K h2) (toGLCentralizer K u v g)
  change Matrix.blockDiagonal' (fun s => (blockUnits K u v h2 g s).val) = g.val.val.val at hr
  have hp : g.val.val.valᵀ * form K u v * g.val.val.val = form K u v := g.val.property
  rw [← hr, form_blocks, Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul] at hp
  change (blockUnits K u v h2 g s).valᵀ * factorForm K u v s *
    (blockUnits K u v h2 g s).val = factorForm K u v s
  ext i j
  simpa only [Matrix.blockDiagonal'_apply_eq] using
    congrArg (fun A => A ⟨s,i⟩ ⟨s,j⟩) hp

/-- Restriction of an actual centralizer element to its two symplectic blocks. -/
def factorsHom (h2 : (2 : K) ≠ 0) :
    Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)) →*
      (∀ s : Bool, factorGroup K u v s) where
  toFun g s := ⟨blockUnits K u v h2 g s, blockUnits_mem K u v h2 g s⟩
  map_one' := by funext s; apply Subtype.ext; exact congrFun (map_one (blockUnits K u v h2)) s
  map_mul' g h := by funext s; apply Subtype.ext; exact congrFun (map_mul (blockUnits K u v h2) g h) s

private theorem assemble_symplectic (B : ∀ s : Bool, factorGroup K u v s) :
    DiagonalEigenblockFactorsR6.assembleUnit K Bool (sizes u v) (fun s => (B s).val) ∈ symplectic K u v := by
  change (Matrix.blockDiagonal' (fun s => (B s).val.val))ᵀ * form K u v *
    Matrix.blockDiagonal' (fun s => (B s).val.val) = form K u v
  rw [form_blocks, Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext s
  exact (B s).property

private def assemble (B : ∀ s : Bool, factorGroup K u v s) :
    Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)) :=
  ⟨⟨DiagonalEigenblockFactorsR6.assembleUnit K Bool (sizes u v) (fun s => (B s).val), assemble_symplectic K u v B⟩, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Subtype.ext
    have he := Subgroup.mem_centralizer_singleton_iff.mp
      (DiagonalEigenblockFactorsR6.assemble_mem K Bool (sizes u v) (signs K) (fun s => (B s).val))
    rw [← parameter_diagonal] at he
    exact he⟩

/-- The full centralizer is the product of the two actual paired-form groups. -/
def centralizerEquiv (h2 : (2 : K) ≠ 0) :
    Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)) ≃*
      (∀ s : Bool, factorGroup K u v s) where
  toFun := factorsHom K u v h2
  invFun := assemble K u v
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact DiagonalEigenblockFactorsR6.reconstruct K Bool (sizes u v) (signs K)
      (signs_injective K h2) (toGLCentralizer K u v g)
  right_inv B := by
    funext s
    apply Subtype.ext
    apply Units.ext
    ext i j
    change Matrix.blockDiagonal' (fun t => (B t).val.val) ⟨s,i⟩ ⟨s,j⟩ = (B s).val.val i j
    exact Matrix.blockDiagonal'_apply_eq _ _ _ _
  map_mul' := map_mul (factorsHom K u v h2)

theorem centralizerEquiv_matrix (h2 : (2 : K) ≠ 0)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)))
    (s : Bool) (i j : Fin (sizes u v s)) :
    (centralizerEquiv K u v h2 g s).val.val i j = g.val.val.val ⟨s,i⟩ ⟨s,j⟩ := rfl

theorem centralizerEquiv_reconstruct (h2 : (2 : K) ≠ 0)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v))) :
    Matrix.blockDiagonal' (fun s => (centralizerEquiv K u v h2 g s).val.val) =
      g.val.val.val :=
  DiagonalEigenblockFactorsR6.reconstruct K Bool (sizes u v) (signs K) (signs_injective K h2) (toGLCentralizer K u v g)

theorem centralizerEquiv_coefficients (h2 : (2 : K) ≠ 0) (sigma : K ≃+* K)
    (g : Subgroup.centralizer ({originalParameter K u v} : Set (symplectic K u v)))
    (s : Bool) :
    (centralizerEquiv K u v h2 (centralizerField K u v sigma g) s).val.val =
      ((centralizerEquiv K u v h2 g s).val.val).map sigma := rfl

end Feit.HigherBSingletonSymplecticFactorsR57

import Feit.ProjectiveDiagonalCentralizerR6
import Mathlib.Data.Matrix.Block

/-! Literal general-linear eigenblock factors of a diagonal matrix centralizer.
The eigenvalues on the outer index are injective, but zero-size eigenblocks
are allowed. No connectedness or algebraic-group statement is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.DiagonalEigenblockFactorsR6
open Matrix ProjectiveDiagonalCentralizerR6

variable (K S : Type*) [Field K] [Fintype S] [DecidableEq S]
  (m : S→ℕ) (lam : S→Kˣ)

abbrev Index := Σs : S,Fin (m s)
abbrev Factors := ∀s : S,GeneralLinearGroup (Fin (m s)) K

def matrix : GeneralLinearGroup (Index S m) K :=
  diagonalUnit K _ (fun i => lam i.1)

abbrev centralizer := Subgroup.centralizer {matrix K S m lam}

def extract (A : Matrix (Index S m) (Index S m) K) (s : S) :
    Matrix (Fin (m s)) (Fin (m s)) K := fun i j => A ⟨s,i⟩ ⟨s,j⟩

theorem extract_blockDiagonal (B : ∀s : S, Matrix (Fin (m s)) (Fin (m s)) K) :
    extract K S m (Matrix.blockDiagonal' B)=B := by
  funext s i j
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem reconstruct (hlam : Function.Injective lam) (g : centralizer K S m lam) :
    Matrix.blockDiagonal' (extract K S m g.val.val)=g.val.val := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases hst : s=t
  · subst t
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hst]
    symm
    exact (mem_ordinaryCentralizer_iff_entries K _ (fun i : Index S m => lam i.1) g.val).mp
      g.property ⟨s,i⟩ ⟨t,j⟩ (fun h => hst (hlam h))

def blockHom (hlam : Function.Injective lam) (s : S) : centralizer K S m lam →* Matrix (Fin (m s)) (Fin (m s)) K where
  toFun g := extract K S m g.val.val s
  map_one' := by
    ext i j
    simp [extract,Matrix.one_apply]
  map_mul' g h := by
    change extract K S m (g.val.val*h.val.val) s=_
    rw [← reconstruct K S m lam hlam g,← reconstruct K S m lam hlam h,
      ← Matrix.blockDiagonal'_mul]
    simp only [extract_blockDiagonal]

def factorsHom (hlam : Function.Injective lam) : centralizer K S m lam →* Factors K S m where
  toFun g s := (blockHom K S m lam hlam s).toHomUnits g
  map_one' := by funext s; exact map_one _
  map_mul' g h := by funext s; exact map_mul _ g h

def assembleUnit (B : Factors K S m) : GeneralLinearGroup (Index S m) K where
  val := Matrix.blockDiagonal' (fun s => (B s).val)
  inv := Matrix.blockDiagonal' (fun s => (B s).inv)
  val_inv := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.val_inv]
    exact Matrix.blockDiagonal'_one
  inv_val := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.inv_val]
    exact Matrix.blockDiagonal'_one

theorem assemble_mem (B : Factors K S m) : assembleUnit K S m B∈centralizer K S m lam := by
  apply (mem_ordinaryCentralizer_iff_entries K _ (fun i : Index S m => lam i.1) _).mpr
  intro i j h
  change Matrix.blockDiagonal' (fun s => (B s).val) i j=0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (fun he => h (congrArg lam he))

def assembleHom : Factors K S m →* centralizer K S m lam where
  toFun B := ⟨assembleUnit K S m B,assemble_mem K S m lam B⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact Matrix.blockDiagonal'_one
  map_mul' B C := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.blockDiagonal' (fun s => (B s).val*(C s).val)=
      Matrix.blockDiagonal' (fun s => (B s).val)*Matrix.blockDiagonal' (fun s => (C s).val)
    exact Matrix.blockDiagonal'_mul _ _

theorem assemble_factors (hlam : Function.Injective lam) (g : centralizer K S m lam) :
    assembleHom K S m lam (factorsHom K S m lam hlam g)=g := by
  apply Subtype.ext
  apply Units.ext
  exact reconstruct K S m lam hlam g

theorem factors_assemble (hlam : Function.Injective lam) (B : Factors K S m) :
    factorsHom K S m lam hlam (assembleHom K S m lam B)=B := by
  funext s
  apply Units.ext
  ext i j
  change Matrix.blockDiagonal' (fun t => (B t).val) ⟨s,i⟩ ⟨s,j⟩=(B s).val i j
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

def centralizerEquiv (hlam : Function.Injective lam) : centralizer K S m lam ≃* Factors K S m where
  toFun := factorsHom K S m lam hlam
  invFun := assembleHom K S m lam
  left_inv := assemble_factors K S m lam hlam
  right_inv := factors_assemble K S m lam hlam
  map_mul' := map_mul (factorsHom K S m lam hlam)

theorem centralizerEquiv_apply (hlam : Function.Injective lam) (g : centralizer K S m lam) (s : S) (i j : Fin (m s)) :
    (centralizerEquiv K S m lam hlam g s).val i j=g.val.val ⟨s,i⟩ ⟨s,j⟩ := rfl

end Feit.DiagonalEigenblockFactorsR6

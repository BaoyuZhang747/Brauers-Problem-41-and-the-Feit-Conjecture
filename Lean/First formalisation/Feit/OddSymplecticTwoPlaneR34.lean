import Feit.OddSymplecticRotation2R34
import Mathlib.Data.Matrix.Block

/-! Native comparison of the first symplectic plane with a simultaneous block.
The plane index is the second coordinate; a second plane suffices at rank two.
Only the natural representation and its scalar quotient kernel are inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticTwoPlaneR34
open Matrix
open scoped MatrixGroups

variable {k P : Type*} [Field k] [Fintype P] [DecidableEq P]

def firstMatrix (p0 : P) (M : Matrix (Fin 2) (Fin 2) k) :
    Matrix (Fin 2 × P) (Fin 2 × P) k :=
  blockDiagonal (fun p => if p = p0 then M else 1)

def sameMatrix (B : Matrix (Fin 2) (Fin 2) k) :
    Matrix (Fin 2 × P) (Fin 2 × P) k := blockDiagonal (fun _ : P => B)

theorem first_scalar_same (p0 p1 : P) (hne : p1 ≠ p0)
    (M B : Matrix (Fin 2) (Fin 2) k) (c : k)
    (h : firstMatrix p0 M = c • sameMatrix (P := P) B) : M = 1 := by
  have h0 (a b : Fin 2) := congrArg (fun X => X (a, p0) (b, p0)) h
  have h1 (a b : Fin 2) := congrArg (fun X => X (a, p1) (b, p1)) h
  have he0 (a b : Fin 2) : M a b = c * B a b := by
    simpa only [firstMatrix, sameMatrix, blockDiagonal_apply_eq, if_pos rfl, ite_true,
      Matrix.smul_apply, smul_eq_mul] using h0 a b
  have he1 (a b : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) k) a b = c * B a b := by
    simpa only [firstMatrix, sameMatrix, blockDiagonal_apply_eq, if_neg hne,
      Matrix.smul_apply, smul_eq_mul] using h1 a b
  ext a b
  exact (he0 a b).trans (he1 a b).symm

variable {G D : Type*} [Group G] [Group D]

theorem first_simultaneous_eq_one (p0 p1 : P) (hne : p1 ≠ p0)
    (rho : G →* GL (Fin 2 × P) k) (pi : G →* D)
    (first : SL(2, k) →* G) (simultaneous : GL (Fin 2) k →* G)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × P) (Fin 2 × P) k) = firstMatrix p0 M)
    (hsim : ∀ B, (rho (simultaneous B) : Matrix (Fin 2 × P) (Fin 2 × P) k) = sameMatrix B)
    (hker : ∀ g, pi g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × P) c)
    (M : SL(2, k)) (B : GL (Fin 2) k) (he : pi (first M) = pi (simultaneous B)) : M = 1 := by
  obtain ⟨c, hc⟩ := hker (first M * (simultaneous B)⁻¹) (by
    rw [map_mul, map_inv, he, mul_inv_cancel])
  have hg : rho (first M) = GeneralLinearGroup.scalar (Fin 2 × P) c * rho (simultaneous B) := by
    rw [← hc, map_mul, map_inv, inv_mul_cancel_right]
  have hm := congrArg (fun X : GL (Fin 2 × P) k => (X : Matrix (Fin 2 × P) (Fin 2 × P) k)) hg
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul] at hm
  rw [hfirst, hsim] at hm
  apply Subtype.ext
  exact first_scalar_same p0 p1 hne M B (c : k) hm

theorem first_injective (p0 p1 : P) (hne : p1 ≠ p0)
    (rho : G →* GL (Fin 2 × P) k) (pi : G →* D)
    (first : SL(2, k) →* G) (simultaneous : GL (Fin 2) k →* G)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × P) (Fin 2 × P) k) = firstMatrix p0 M)
    (hsim : ∀ B, (rho (simultaneous B) : Matrix (Fin 2 × P) (Fin 2 × P) k) = sameMatrix B)
    (hker : ∀ g, pi g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × P) c) :
    Function.Injective (pi.comp first) := by
  apply (injective_iff_map_eq_one (pi.comp first)).mpr
  intro M hM
  exact first_simultaneous_eq_one p0 p1 hne rho pi first simultaneous hfirst hsim hker M 1
    (by simpa only [MonoidHom.comp_apply, map_one] using hM)

theorem first_simultaneous_disjoint (p0 p1 : P) (hne : p1 ≠ p0)
    (rho : G →* GL (Fin 2 × P) k) (pi : G →* D)
    (first : SL(2, k) →* G) (simultaneous : GL (Fin 2) k →* G)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × P) (Fin 2 × P) k) = firstMatrix p0 M)
    (hsim : ∀ B, (rho (simultaneous B) : Matrix (Fin 2 × P) (Fin 2 × P) k) = sameMatrix B)
    (hker : ∀ g, pi g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × P) c) :
    (pi.comp first).range ⊓ (pi.comp simultaneous).range = ⊥ := by
  apply bot_unique
  rintro x ⟨⟨M, rfl⟩, B, hB⟩
  have hm := first_simultaneous_eq_one p0 p1 hne rho pi first simultaneous hfirst hsim hker M B hB.symm
  apply Subgroup.mem_bot.mpr
  simp only [MonoidHom.comp_apply, hm, map_one]

theorem first_simultaneous_commute (p0 : P)
    (rho : G →* GL (Fin 2 × P) k) (hrho : Function.Injective rho)
    (first : SL(2, k) →* G) (simultaneous : GL (Fin 2) k →* G)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × P) (Fin 2 × P) k) = firstMatrix p0 M)
    (hsim : ∀ B, (rho (simultaneous B) : Matrix (Fin 2 × P) (Fin 2 × P) k) = sameMatrix B)
    (M : SL(2, k)) (B : GL (Fin 2) k)
    (hcomm : Commute (M : Matrix (Fin 2) (Fin 2) k) (B : Matrix (Fin 2) (Fin 2) k)) :
    Commute (first M) (simultaneous B) := by
  change first M * simultaneous B = simultaneous B * first M
  apply hrho
  apply Units.ext
  simp only [map_mul, Units.val_mul, hfirst, hsim, firstMatrix, sameMatrix,
    ← blockDiagonal_mul]
  apply congrArg blockDiagonal
  funext p
  by_cases hp : p = p0
  · simpa only [if_pos hp] using hcomm.eq
  · simp only [if_neg hp, one_mul, mul_one]

end Feit.OddSymplecticTwoPlaneR34

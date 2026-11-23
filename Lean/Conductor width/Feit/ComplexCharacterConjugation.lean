import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Inverse values of actual complex characters

A finite-order complex linear automorphism is annihilated by the separable
polynomial X^n - 1. Its eigenspaces therefore supply an actual basis, whose
eigenvalues are roots of unity. In this same basis the inverse has the complex
conjugate eigenvalues, proving the literal trace identity. This applies to every
finite-dimensional finite-group representation, without irreducibility.
-/

noncomputable section
namespace Feit.ComplexCharacterConjugation

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The trace of the inverse of a finite-order complex automorphism is the
complex conjugate trace, proved using an eigenbasis. -/
theorem trace_inv_eq_star_of_pow_eq_one (t : (Module.End ℂ V)ˣ) {n : ℕ}
    (hn : 0 < n) (ht : t ^ n = 1) :
    LinearMap.trace ℂ V ((t⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) =
      star (LinearMap.trace ℂ V (t : Module.End ℂ V)) := by
  classical
  have hpow : (t : Module.End ℂ V) ^ n = 1 := congrArg Units.val ht
  have hss : (t : Module.End ℂ V).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ n - 1)
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr
        (Nat.cast_ne_zero.mpr hn.ne')).squarefree
    · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, hpow, sub_self]
  let d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (t : Module.End ℂ V).eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let I := (z : ℂ) × Fin (finrank ℂ ((t : Module.End ℂ V).eigenspace z))
  let b : Basis I ℂ V := d.collectedBasis fun z => finBasis ℂ _
  let : Fintype I := FiniteDimensional.fintypeBasisIndex b
  have hb (i : I) : (t : Module.End ℂ V) (b i) = i.1 • b i :=
    Module.End.mem_eigenspace_iff.mp (d.collectedBasis_mem _ i)
  have hzpow (i : I) : i.1 ^ n = 1 := by
    have he : (t : Module.End ℂ V).HasEigenvector i.1 (b i) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (hb i), b.ne_zero i⟩
    have hepow := he.pow_apply n
    rw [hpow, Module.End.one_apply] at hepow
    apply smul_left_injective ℂ (b.ne_zero i)
    simpa only [one_smul] using hepow.symm
  have hz0 (i : I) : i.1 ≠ 0 := by
    intro h
    have hfalse := hzpow i
    rw [h, zero_pow hn.ne'] at hfalse
    exact zero_ne_one hfalse
  have hinv (i : I) : ((t⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) (b i) = star i.1 • b i := by
    have he := congrArg (fun v => ((t⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) v) (hb i)
    have he' : b i = i.1 • ((t⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) (b i) := by
      simpa only [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply,
        map_smul] using he
    have hconj : i.1⁻¹ = star i.1 :=
      Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (hzpow i) hn.ne')
    calc
      ((t⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) (b i) =
          i.1⁻¹ • (i.1 • ((t⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) (b i)) := by
        rw [← mul_smul, inv_mul_cancel₀ (hz0 i), one_smul]
      _ = i.1⁻¹ • b i := by rw [← he']
      _ = star i.1 • b i := by rw [hconj]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, hb, hinv,
    map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, star_sum]

/-- Literal inverse/conjugate identity for any finite-dimensional complex
representation of a finite group. -/
theorem character_inv {G : Type*} [Group G] [Finite G]
    (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = star (ρ.character g) := by
  have h := trace_inv_eq_star_of_pow_eq_one (ρ.asGroupHom g)
    (Nat.card_pos (α := G)) (by rw [← map_pow, pow_card_eq_one', map_one])
  simpa only [← map_inv, Representation.character, Representation.asGroupHom_apply] using h

/-- The actual dual character is the complex conjugate character. -/
theorem character_dual {G : Type*} [Group G] [Finite G]
    (ρ : Representation ℂ G V) (g : G) :
    ρ.dual.character g = star (ρ.character g) := by
  rw [Representation.char_dual, character_inv]

end Feit.ComplexCharacterConjugation

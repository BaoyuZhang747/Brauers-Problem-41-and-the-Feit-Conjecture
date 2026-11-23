import Feit.G2PrincipalHeckeEvaluationR26
import Feit.G2PrincipalNormalizedInterchangeR26

/-! The literal generator swap of the canonical equal-parameter G2 presentation
is constructed, and the SAME normalized matrix implements it on every Hecke
element. No original flag permutation or character-label attachment is assumed. -/
noncomputable section
namespace Feit.G2PrincipalHeckeSwapR26
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalNormalizedInterchangeR26
open Feit.G2PrincipalAbsoluteIrreducibilityR26

abbrev gen (q : ℚ) (i : Fin 2) : Hecke q :=
  CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) i

def swapped (q : ℚ) (i : Fin 2) : Hecke q := gen q i.rev

theorem swapped_quadratic (q : ℚ) (i : Fin 2) :
    (swapped q i - algebraMap ℚ (Hecke q) q) * (swapped q i + 1) = 0 :=
  CoxeterHeckePresentationR2.quadratic ℚ CoxeterMatrix.G₂ (fun _ => q) i.rev

theorem swapped_braid (q : ℚ) (i j : Fin 2) :
    CoxeterHeckePresentationR2.word (swapped q) (CoxeterSystem.braidWord CoxeterMatrix.G₂ i j) =
      CoxeterHeckePresentationR2.word (swapped q) (CoxeterSystem.braidWord CoxeterMatrix.G₂ j i) := by
  fin_cases i <;> fin_cases j
  · rfl
  · change CoxeterHeckePresentationR2.word (gen q) [1, 0, 1, 0, 1, 0] =
      CoxeterHeckePresentationR2.word (gen q) [0, 1, 0, 1, 0, 1]
    exact CoxeterHeckePresentationR2.braid ℚ CoxeterMatrix.G₂ (fun _ => q) 1 0
  · change CoxeterHeckePresentationR2.word (gen q) [0, 1, 0, 1, 0, 1] =
      CoxeterHeckePresentationR2.word (gen q) [1, 0, 1, 0, 1, 0]
    exact CoxeterHeckePresentationR2.braid ℚ CoxeterMatrix.G₂ (fun _ => q) 0 1
  · rfl

def swapHom (q : ℚ) : Hecke q →ₐ[ℚ] Hecke q :=
  CoxeterHeckePresentationR2.evaluate ℚ CoxeterMatrix.G₂ (fun _ => q)
    (swapped q) (swapped_quadratic q) (swapped_braid q)

theorem swapHom_generator (q : ℚ) (i : Fin 2) : swapHom q (gen q i) = gen q i.rev :=
  CoxeterHeckePresentationR2.evaluate_generator ℚ CoxeterMatrix.G₂ (fun _ => q)
    (swapped q) (swapped_quadratic q) (swapped_braid q) i

theorem swapHom_square (q : ℚ) : (swapHom q).comp (swapHom q) = AlgHom.id ℚ (Hecke q) := by
  apply CoxeterHeckePresentationR2.hom_ext ℚ CoxeterMatrix.G₂ (fun _ => q)
  intro i
  change swapHom q (swapHom q (gen q i)) = gen q i
  rw [swapHom_generator, swapHom_generator, Fin.rev_rev]

def swap (q : ℚ) : Hecke q ≃ₐ[ℚ] Hecke q :=
  AlgEquiv.ofAlgHom (swapHom q) (swapHom q) (swapHom_square q) (swapHom_square q)

theorem swap_generator (q : ℚ) (i : Fin 2) : swap q (gen q i) = gen q i.rev :=
  swapHom_generator q i

theorem normalized_covariance (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1)
    (h : Hecke q) :
    normalized q ε * scalarEvaluation ℂ q ε (by linarith) hε h =
      scalarEvaluation ℂ q ε (by linarith) hε (swap q h) * normalized q ε := by
  let F := scalarEvaluation ℂ q ε (by linarith : q + 1 ≠ 0) hε
  change normalized q ε * F h = F (swap q h) * normalized q ε
  refine CoxeterHeckePresentationR2.generator_induction ℚ CoxeterMatrix.G₂ (fun _ => q)
    (P := fun x => normalized q ε * F x = F (swap q x) * normalized q ε) ?_ ?_ ?_ ?_ h
  · intro r
    simp only [AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes r (normalized q ε)).symm
  · intro i
    change normalized q ε * F (gen q i) = F (swap q (gen q i)) * normalized q ε
    rw [swap_generator]
    dsimp only [F]
    rw [scalarEvaluation_generator, scalarEvaluation_generator]
    fin_cases i
    · simpa [images, scalarExtension_apply] using normalized_left q ε
    · simpa [images, scalarExtension_apply] using normalized_right q ε
  · intro x y hx hy
    simp only [map_add, mul_add, add_mul, hx, hy]
  · intro x y hx hy
    simp only [map_mul]
    calc
      normalized q ε * (F x * F y) = (normalized q ε * F x) * F y := (mul_assoc _ _ _).symm
      _ = (F (swap q x) * normalized q ε) * F y := by rw [hx]
      _ = F (swap q x) * (F (swap q y) * normalized q ε) := by rw [mul_assoc, hy]
      _ = (F (swap q x) * F (swap q y)) * normalized q ε := (mul_assoc _ _ _).symm

theorem normalized_conjugation (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1)
    (h : Hecke q) :
    normalized q ε * scalarEvaluation ℂ q ε (by linarith) hε h * normalized q ε =
      scalarEvaluation ℂ q ε (by linarith) hε (swap q h) := by
  rw [normalized_covariance q ε hq hε h, mul_assoc, normalized_square q ε hq hε, mul_one]

end Feit.G2PrincipalHeckeSwapR26

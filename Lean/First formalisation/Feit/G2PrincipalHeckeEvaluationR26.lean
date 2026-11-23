import Feit.G2PrincipalAbsoluteIrreducibilityR26
import Feit.CoxeterHeckeAtOneR25

/-! The two literal displayed blocks evaluate the equal-parameter canonical G2
Hecke presentation onto the full rational matrix algebra. The evaluation is
absolutely irreducible. The original flag module and character labels remain
separate; no dimension or classification of the full Hecke algebra is supplied. -/
noncomputable section
namespace Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeMatricesR26 Feit.G2PrincipalMatrixImageR26
open Feit.G2PrincipalAbsoluteIrreducibilityR26
open scoped Matrix

abbrev Hecke (q : ℚ) :=
  CoxeterHeckePresentationR2.Algebra ℚ CoxeterMatrix.G₂ (fun _ => q)

def images (q ε : ℚ) : Fin 2 → Mat := ![A q, B q ε]

theorem images_quadratic (q ε : ℚ) (i : Fin 2) :
    (images q ε i - algebraMap ℚ Mat q) * (images q ε i + 1) = 0 := by
  have hs : images q ε i * images q ε i =
      q • 1 + (q - 1) • images q ε i := by
    fin_cases i
    · exact A_quadratic q
    · exact B_quadratic q ε
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [sub_mul, mul_add, mul_one, smul_mul_assoc, one_mul]
  rw [hs, sub_smul, one_smul]
  abel

theorem images_braid (q ε : ℚ) (hq : q + 1 ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (i j : Fin 2) :
    CoxeterHeckePresentationR2.word (images q ε) (CoxeterSystem.braidWord CoxeterMatrix.G₂ i j) =
      CoxeterHeckePresentationR2.word (images q ε) (CoxeterSystem.braidWord CoxeterMatrix.G₂ j i) := by
  fin_cases i <;> fin_cases j
  · rfl
  · simpa [CoxeterMatrix.G₂, CoxeterSystem.braidWord, CoxeterSystem.alternatingWord,
      CoxeterHeckePresentationR2.word, images, pow_succ, mul_assoc] using braid_six q ε hq hε
  · simpa [CoxeterMatrix.G₂, CoxeterSystem.braidWord, CoxeterSystem.alternatingWord,
      CoxeterHeckePresentationR2.word, images, pow_succ, mul_assoc] using (braid_six q ε hq hε).symm
  · rfl

def evaluation (q ε : ℚ) (hq : q + 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    Hecke q →ₐ[ℚ] Mat :=
  CoxeterHeckePresentationR2.evaluate ℚ CoxeterMatrix.G₂ (fun _ => q) (images q ε)
    (images_quadratic q ε) (images_braid q ε hq hε)

theorem evaluation_generator (q ε : ℚ) (hq : q + 1 ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (i : Fin 2) :
    evaluation q ε hq hε (CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) i) =
      images q ε i := by
  exact CoxeterHeckePresentationR2.evaluate_generator ℚ CoxeterMatrix.G₂ (fun _ => q)
    (images q ε) (images_quadratic q ε) (images_braid q ε hq hε) i

theorem evaluation_surjective (q ε : ℚ) (hq : 1 < q) (hε : ε = 1 ∨ ε = -1) :
    Function.Surjective (evaluation q ε (by linarith) hε) := by
  apply (AlgHom.range_eq_top _).mp
  apply subalgebra_eq_top q ε hq hε
  · exact ⟨CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) 0,
      evaluation_generator q ε (by linarith) hε 0⟩
  · exact ⟨CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) 1,
      evaluation_generator q ε (by linarith) hε 1⟩

def scalarEvaluation (K : Type*) [Field K] [Algebra ℚ K]
    (q ε : ℚ) (hq : q + 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    Hecke q →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K :=
  (scalarExtension K).comp (evaluation q ε hq hε)

theorem scalarEvaluation_generator (K : Type*) [Field K] [Algebra ℚ K]
    (q ε : ℚ) (hq : q + 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) (i : Fin 2) :
    scalarEvaluation K q ε hq hε
      (CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) i) =
      (images q ε i).map (algebraMap ℚ K) := by
  simp only [scalarEvaluation, AlgHom.comp_apply, evaluation_generator, scalarExtension_apply]

theorem scalarEvaluation_invariant_subspace (K : Type*) [Field K] [Algebra ℚ K]
    (q ε : ℚ) (hq : 1 < q) (hε : ε = 1 ∨ ε = -1)
    (P : Submodule K (Fin 2 → K))
    (hP : ∀ h : Hecke q, ∀ v ∈ P, scalarEvaluation K q ε (by linarith) hε h *ᵥ v ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  apply invariant_subspace_eq_bot_or_top K q ε hq hε P
  · intro v hv
    simpa [scalarEvaluation_generator, images] using
      hP (CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) 0) v hv
  · intro v hv
    simpa [scalarEvaluation_generator, images] using
      hP (CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) 1) v hv

end Feit.G2PrincipalHeckeEvaluationR26

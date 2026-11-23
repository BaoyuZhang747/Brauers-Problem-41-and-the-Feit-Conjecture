import Feit.G2PrincipalSplitR27
import Feit.MatrixProductSimpleActionR27

/-! The six actual canonical evaluations exhaust all nonzero simple rational
actions. The equivalences and dimensions are derived; no decomposition or
finite-dimensional premise and no original flag/character dictionary is used. -/
noncomputable section
namespace Feit.G2PrincipalSimpleExhaustionR27
open Feit.G2PrincipalSplitR27 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalScalarCharactersR26 Feit.MatrixProductSimpleActionR27
open Feit.StandardMatrixProductCornerR2
open scoped Matrix

abbrev Label := (Bool × Bool) ⊕ Bool

abbrev blockSize : Label → ℕ
  | .inl _ => 1
  | .inr _ => 2

abbrev Index (i : Label) := Fin (blockSize i)
abbrev Column (i : Label) := Index i → ℚ
abbrev ProductMatrices := MatrixProduct (K := ℚ) Index

def targetMatrixEquiv : SplitTarget ≃ₐ[ℚ] ProductMatrices where
  toFun x i := match i with
    | .inl p => fun _ _ => x.1 p
    | .inr false => x.2.1
    | .inr true => x.2.2
  invFun M := ((fun p => M (.inl p) (0 : Fin 1) (0 : Fin 1)), M (.inr false), M (.inr true))
  left_inv x := by rcases x with ⟨f, M, N⟩; rfl
  right_inv M := by
    funext i
    cases i with
    | inl p =>
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    | inr b => cases b <;> rfl
  map_add' x y := by
    funext i
    cases i with
    | inl p => rfl
    | inr b => cases b <;> rfl
  map_mul' x y := by
    funext i
    cases i with
    | inl p =>
      ext a b
      change x.1 p * y.1 p = ∑ k : Index (.inl p), x.1 p * y.1 p
      simp [Index, blockSize]
    | inr b => cases b <;> rfl
  commutes' r := by
    funext i
    cases i with
    | inl p =>
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    | inr b => cases b <;> rfl

def matrixSplit (q : ℚ) (hq : 1 < q) : Hecke q ≃ₐ[ℚ] ProductMatrices :=
  (splitEquiv q hq).trans targetMatrixEquiv

theorem scalar_coordinate (q : ℚ) (hq : 1 < q) (x : Hecke q) (p : Bool × Bool) :
    matrixSplit q hq x (.inl p) = fun _ _ => character q p.1 p.2 x := rfl

theorem plus_coordinate (q : ℚ) (hq : 1 < q) (x : Hecke q) :
    matrixSplit q hq x (.inr false) = plusEvaluation q hq x := rfl

theorem minus_coordinate (q : ℚ) (hq : 1 < q) (x : Hecke q) :
    matrixSplit q hq x (.inr true) = minusEvaluation q hq x := rfl

def scalarColumnEquiv (p : Bool × Bool) : Column (.inl p) ≃ₗ[ℚ] ℚ where
  toFun v := v (0 : Fin 1)
  invFun r _ := r
  left_inv v := by ext i; fin_cases i; rfl
  right_inv r := rfl
  map_add' v w := rfl
  map_smul' r v := rfl

theorem scalar_action (q : ℚ) (hq : 1 < q) (x : Hecke q)
    (p : Bool × Bool) (v : Column (.inl p)) :
    scalarColumnEquiv p (matrixSplit q hq x (.inl p) *ᵥ v) =
      character q p.1 p.2 x * scalarColumnEquiv p v := by
  change ((fun _ _ : Fin 1 => character q p.1 p.2 x) *ᵥ (v : Fin 1 → ℚ)) 0 =
    character q p.1 p.2 x * v (0 : Fin 1)
  simp [Matrix.mulVec, dotProduct]

theorem six_labels : Fintype.card Label = 6 := by decide

theorem column_nontrivial (i : Label) : Nontrivial (Column i) := by
  cases i <;> dsimp [Column, Index, blockSize] <;> infer_instance

theorem column_finrank (i : Label) : Module.finrank ℚ (Column i) = blockSize i := by
  simp [Column, Index, Module.finrank_pi, Module.finrank_self]

theorem every_column_simple (q : ℚ) (hq : 1 < q) (i : Label)
    (P : Submodule ℚ (Column i))
    (hP : ∀ x : Hecke q, ∀ v ∈ P, matrixSplit q hq x i *ᵥ v ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  cases i with
  | inl p =>
    letI : IsSimpleOrder (Submodule ℚ (Column (.inl p))) :=
      is_simple_module_of_finrank_eq_one (K := ℚ) (A := ℚ)
        (by simpa [blockSize] using column_finrank (.inl p))
    exact eq_bot_or_eq_top P
  | inr b =>
    cases b
    · dsimp [Column, Index, blockSize] at P hP ⊢
      apply scalarEvaluation_invariant_subspace ℚ q 1 hq (Or.inl rfl) P
      intro x v hv
      have he : scalarEvaluation ℚ q 1 (by linarith) (Or.inl rfl) x *ᵥ v =
          matrixSplit q hq x (.inr false) *ᵥ v := by
        ext a
        simp [scalarEvaluation, G2PrincipalAbsoluteIrreducibilityR26.scalarExtension_apply,
          plus_coordinate, plusEvaluation, Index, blockSize, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [he]
      exact hP x v hv
    · dsimp [Column, Index, blockSize] at P hP ⊢
      apply scalarEvaluation_invariant_subspace ℚ q (-1) hq (Or.inr rfl) P
      intro x v hv
      have he : scalarEvaluation ℚ q (-1) (by linarith) (Or.inr rfl) x *ᵥ v =
          matrixSplit q hq x (.inr true) *ᵥ v := by
        ext a
        simp [scalarEvaluation, G2PrincipalAbsoluteIrreducibilityR26.scalarExtension_apply,
          minus_coordinate, minusEvaluation, Index, blockSize, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [he]
      exact hP x v hv

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Nontrivial V]

theorem existsUnique_simple_label (q : ℚ) (hq : 1 < q)
    (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ) :
    ∃! i : Label, ∃ e : Column i ≃ₗ[ℚ] V,
      ∀ x v, e (matrixSplit q hq x i *ᵥ v) = ρ x (e v) := by
  let R : ProductMatrices →ₐ[ℚ] Module.End ℚ V :=
    ρ.comp (matrixSplit q hq).symm.toAlgHom
  have hR : IsSimpleAction R := by
    intro P hP
    apply hρ P
    intro x v hv
    simpa [R] using hP (matrixSplit q hq x) v hv
  obtain ⟨i, ⟨e, he⟩, hi⟩ := existsUnique_column_equivalence Index R hR
  refine ⟨i, ⟨e, ?_⟩, ?_⟩
  · intro x v
    simpa [R] using he (matrixSplit q hq x) v
  · rintro j ⟨f, hf⟩
    apply hi j
    refine ⟨f, ?_⟩
    intro A v
    simpa [R] using hf ((matrixSplit q hq).symm A) v

theorem simple_action_dimension (q : ℚ) (hq : 1 < q)
    (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ) :
    FiniteDimensional ℚ V ∧ (Module.finrank ℚ V = 1 ∨ Module.finrank ℚ V = 2) := by
  obtain ⟨i, ⟨e, he⟩, hi⟩ := existsUnique_simple_label q hq ρ hρ
  have hfinite : FiniteDimensional ℚ V := e.finiteDimensional
  refine ⟨hfinite, ?_⟩
  have hdim : Module.finrank ℚ V = blockSize i := e.finrank_eq.symm.trans (column_finrank i)
  cases i with
  | inl p => exact Or.inl hdim
  | inr b => exact Or.inr hdim

end Feit.G2PrincipalSimpleExhaustionR27

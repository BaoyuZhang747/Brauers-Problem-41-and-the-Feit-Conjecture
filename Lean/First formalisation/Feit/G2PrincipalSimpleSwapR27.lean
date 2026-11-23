import Feit.G2PrincipalSimpleExhaustionR27

/-! The actual canonical generator swap has a derived action on every simple
rational module. This is the canonical algebra's fixed-label criterion, not
an identification of an original flag permutation or its field subgroup. -/
noncomputable section
namespace Feit.G2PrincipalSimpleSwapR27
open Feit.G2PrincipalSimpleExhaustionR27 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeMatricesR26 Feit.G2PrincipalHeckeSwapR26
open Feit.G2PrincipalScalarCharactersR26 Feit.G2PrincipalSplitR27
open Feit.MatrixProductSimpleActionR27
open scoped Matrix

def swapLabel : Label → Label
  | .inl (a, b) => .inl (b, a)
  | .inr b => .inr b

theorem swapLabel_square (i : Label) : swapLabel (swapLabel i) = i := by
  cases i with
  | inl p => cases p; rfl
  | inr b => rfl

theorem swap_square (q : ℚ) (x : Hecke q) : swap q (swap q x) = x := by
  change swapHom q (swapHom q x) = x
  exact congrArg (fun F : Hecke q →ₐ[ℚ] Hecke q => F x) (swapHom_square q)

theorem rational_covariance (q ε : ℚ) (hq : 1 < q)
    (hε : ε = 1 ∨ ε = -1) (x : Hecke q) :
    T q ε * evaluation q ε (by linarith) hε x =
      evaluation q ε (by linarith) hε (swap q x) * T q ε := by
  let F := evaluation q ε (by linarith : q + 1 ≠ 0) hε
  change T q ε * F x = F (swap q x) * T q ε
  refine CoxeterHeckePresentationR2.generator_induction ℚ CoxeterMatrix.G₂ (fun _ => q)
    (P := fun x => T q ε * F x = F (swap q x) * T q ε) ?_ ?_ ?_ ?_ x
  · intro r
    simp only [AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes r (T q ε)).symm
  · intro i
    change T q ε * F (gen q i) = F (swap q (gen q i)) * T q ε
    rw [swap_generator]
    dsimp only [F]
    rw [evaluation_generator, evaluation_generator]
    fin_cases i
    · simpa [images] using interchange_left q ε
    · simpa [images] using interchange_right q ε
  · intro x y hx hy
    simp only [map_add, mul_add, add_mul, hx, hy]
  · intro x y hx hy
    simp only [map_mul]
    calc
      T q ε * (F x * F y) = (T q ε * F x) * F y := (mul_assoc _ _ _).symm
      _ = (F (swap q x) * T q ε) * F y := by rw [hx]
      _ = F (swap q x) * (F (swap q y) * T q ε) := by rw [mul_assoc, hy]
      _ = (F (swap q x) * F (swap q y)) * T q ε := (mul_assoc _ _ _).symm

def rationalInterchange (q ε : ℚ) (hq : 1 < q) (hε : ε = 1 ∨ ε = -1) :
    (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := by
  have hc : (2 + ε) * q ≠ 0 := ne_of_gt (interchange_scalar_positive q ε (by linarith) hε)
  have hleft : (((2 + ε) * q)⁻¹ • T q ε) * T q ε = 1 := by
    rw [smul_mul_assoc, interchange_square q ε (by linarith), smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hright : T q ε * (((2 + ε) * q)⁻¹ • T q ε) = 1 := by
    rw [mul_smul_comm, interchange_square q ε (by linarith), smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  exact Matrix.toLin'OfInv hleft hright

theorem rationalInterchange_apply (q ε : ℚ) (hq : 1 < q)
    (hε : ε = 1 ∨ ε = -1) (v : Fin 2 → ℚ) :
    rationalInterchange q ε hq hε v = T q ε *ᵥ v := rfl

def columnSwap (q : ℚ) (hq : 1 < q) (i : Label) : Column i ≃ₗ[ℚ] Column (swapLabel i) :=
  match i with
  | .inl (a, b) => (scalarColumnEquiv (a, b)).trans (scalarColumnEquiv (b, a)).symm
  | .inr false => rationalInterchange q 1 hq (Or.inl rfl)
  | .inr true => rationalInterchange q (-1) hq (Or.inr rfl)

theorem columnSwap_covariance (q : ℚ) (hq : 1 < q) (i : Label)
    (x : Hecke q) (v : Column i) :
    columnSwap q hq i (matrixSplit q hq x i *ᵥ v) =
      matrixSplit q hq (swap q x) (swapLabel i) *ᵥ columnSwap q hq i v := by
  cases i with
  | inl p =>
    rcases p with ⟨a, b⟩
    have hchar : character q b a (swap q x) = character q a b x :=
      congrArg (fun F : Hecke q →ₐ[ℚ] ℚ => F x) (character_swap q b a)
    change ((scalarColumnEquiv (a, b)).trans (scalarColumnEquiv (b, a)).symm)
        (matrixSplit q hq x (.inl (a, b)) *ᵥ v) =
      matrixSplit q hq (swap q x) (.inl (b, a)) *ᵥ
        ((scalarColumnEquiv (a, b)).trans (scalarColumnEquiv (b, a)).symm) v
    apply (scalarColumnEquiv (b, a)).injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have hleft := G2PrincipalSimpleExhaustionR27.scalar_action q hq x (a, b) v
    have hright := G2PrincipalSimpleExhaustionR27.scalar_action q hq (swap q x) (b, a)
      ((scalarColumnEquiv (b, a)).symm (scalarColumnEquiv (a, b) v))
    rw [LinearEquiv.apply_symm_apply, hchar] at hright
    exact hleft.trans hright.symm
  | inr b =>
    cases b
    · change T q 1 *ᵥ (plusEvaluation q hq x *ᵥ v) =
        plusEvaluation q hq (swap q x) *ᵥ (T q 1 *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (fun M : Mat => M *ᵥ v) (rational_covariance q 1 hq (Or.inl rfl) x)
    · change T q (-1) *ᵥ (minusEvaluation q hq x *ᵥ v) =
        minusEvaluation q hq (swap q x) *ᵥ (T q (-1) *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (fun M : Mat => M *ᵥ v) (rational_covariance q (-1) hq (Or.inr rfl) x)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Nontrivial V]

theorem simple_twist (q : ℚ) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)
    (hρ : IsSimpleAction ρ) : IsSimpleAction (ρ.comp (swap q).toAlgHom) := by
  intro P hP
  apply hρ P
  intro x v hv
  simpa using hP ((swap q).symm x) v hv

theorem twisted_label_equivalence (q : ℚ) (hq : 1 < q)
    (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V) (i : Label) (e : Column i ≃ₗ[ℚ] V)
    (he : ∀ x v, e (matrixSplit q hq x i *ᵥ v) = ρ x (e v)) :
    ∃ f : Column (swapLabel i) ≃ₗ[ℚ] V,
      ∀ x v, f (matrixSplit q hq x (swapLabel i) *ᵥ v) = ρ (swap q x) (f v) := by
  refine ⟨(columnSwap q hq i).symm.trans e, ?_⟩
  intro x v
  have hc := columnSwap_covariance q hq i (swap q x) ((columnSwap q hq i).symm v)
  rw [swap_square, LinearEquiv.apply_symm_apply] at hc
  have hh := congrArg (columnSwap q hq i).symm hc
  rw [LinearEquiv.symm_apply_apply] at hh
  change e ((columnSwap q hq i).symm (matrixSplit q hq x (swapLabel i) *ᵥ v)) =
    ρ (swap q x) (e ((columnSwap q hq i).symm v))
  rw [← hh, he]

theorem twisted_label_unique (q : ℚ) (hq : 1 < q)
    (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ)
    (i j : Label) (e : Column i ≃ₗ[ℚ] V) (f : Column j ≃ₗ[ℚ] V)
    (he : ∀ x v, e (matrixSplit q hq x i *ᵥ v) = ρ x (e v))
    (hf : ∀ x v, f (matrixSplit q hq x j *ᵥ v) = ρ (swap q x) (f v)) :
    j = swapLabel i := by
  obtain ⟨a, ha, hu⟩ := existsUnique_simple_label q hq
    (ρ.comp (swap q).toAlgHom) (simple_twist q ρ hρ)
  obtain ⟨g, hg⟩ := twisted_label_equivalence q hq ρ i e he
  exact (hu j ⟨f, hf⟩).trans (hu (swapLabel i) ⟨g, hg⟩).symm

theorem swap_fixed_iff_label_fixed (q : ℚ) (hq : 1 < q)
    (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ)
    (i : Label) (e : Column i ≃ₗ[ℚ] V)
    (he : ∀ x v, e (matrixSplit q hq x i *ᵥ v) = ρ x (e v)) :
    (∃ E : V ≃ₗ[ℚ] V, ∀ x v, E (ρ x v) = ρ (swap q x) (E v)) ↔ swapLabel i = i := by
  constructor
  · rintro ⟨E, hE⟩
    have h := twisted_label_unique q hq ρ hρ i i e (e.trans E) he (by
      intro x v
      change E (e (matrixSplit q hq x i *ᵥ v)) = ρ (swap q x) (E (e v))
      rw [he, hE])
    exact h.symm
  · intro hi
    obtain ⟨f, hf⟩ : ∃ f : Column i ≃ₗ[ℚ] V,
        ∀ x v, f (matrixSplit q hq x i *ᵥ v) = ρ (swap q x) (f v) := by
      exact Eq.mp (congrArg (fun j : Label => ∃ f : Column j ≃ₗ[ℚ] V,
        ∀ x v, f (matrixSplit q hq x j *ᵥ v) = ρ (swap q x) (f v)) hi)
        (twisted_label_equivalence q hq ρ i e he)
    refine ⟨e.symm.trans f, ?_⟩
    intro x v
    have hh := he x (e.symm v)
    rw [LinearEquiv.apply_symm_apply] at hh
    have hh' := congrArg e.symm hh
    rw [LinearEquiv.symm_apply_apply] at hh'
    change f (e.symm (ρ x v)) = ρ (swap q x) (f (e.symm v))
    rw [← hh', hf]

theorem scalar_fixed_iff (a b : Bool) : swapLabel (.inl (a, b)) = .inl (a, b) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem matrix_fixed (b : Bool) : swapLabel (.inr b) = .inr b := rfl

theorem mixed_scalar_exchanged :
    swapLabel (.inl (false, true)) = .inl (true, false) ∧
      swapLabel (.inl (true, false)) = .inl (false, true) := ⟨rfl, rfl⟩

end Feit.G2PrincipalSimpleSwapR27

import Feit.G2PrincipalMatrixImageR26

/-! Every scalar extension of either displayed rational block has only trivial
common invariant subspaces. No original G2 constituent is selected here. -/
namespace Feit.G2PrincipalAbsoluteIrreducibilityR26
open Feit.G2PrincipalHeckeMatricesR26 Feit.G2PrincipalMatrixImageR26
open scoped Matrix

variable (K : Type*) [Field K] [Algebra ℚ K]

def scalarExtension : Mat →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K :=
  (Algebra.ofId ℚ K).mapMatrix

@[simp] theorem scalarExtension_apply (M : Mat) :
    scalarExtension K M = M.map (algebraMap ℚ K) := rfl

def preserving (P : Submodule K (Fin 2 → K)) : Subalgebra ℚ Mat where
  carrier := {M | ∀ v ∈ P, scalarExtension K M *ᵥ v ∈ P}
  add_mem' := by
    intro M N hM hN v hv
    rw [map_add, Matrix.add_mulVec]
    exact P.add_mem (hM v hv) (hN v hv)
  mul_mem' := by
    intro M N hM hN v hv
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact hM _ (hN v hv)
  algebraMap_mem' := by
    intro r v hv
    rw [(scalarExtension K).commutes, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    exact P.smul_of_tower_mem r hv

theorem all_matrices_preserve (q ε : ℚ) (hq : 1 < q) (hε : ε = 1 ∨ ε = -1)
    (P : Submodule K (Fin 2 → K))
    (hA : ∀ v ∈ P, (A q).map (algebraMap ℚ K) *ᵥ v ∈ P)
    (hB : ∀ v ∈ P, (B q ε).map (algebraMap ℚ K) *ᵥ v ∈ P)
    (M : Mat) (v : Fin 2 → K) (hv : v ∈ P) :
    scalarExtension K M *ᵥ v ∈ P := by
  have htop : preserving K P = ⊤ :=
    subalgebra_eq_top q ε hq hε (preserving K P) hA hB
  have hm : M ∈ preserving K P := by rw [htop]; trivial
  exact hm v hv

theorem invariant_subspace_eq_bot_or_top (q ε : ℚ) (hq : 1 < q)
    (hε : ε = 1 ∨ ε = -1) (P : Submodule K (Fin 2 → K))
    (hA : ∀ v ∈ P, (A q).map (algebraMap ℚ K) *ᵥ v ∈ P)
    (hB : ∀ v ∈ P, (B q ε).map (algebraMap ℚ K) *ᵥ v ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  classical
  by_cases hp : P = ⊥
  · exact Or.inl hp
  right
  obtain ⟨v, hv, hn⟩ := P.ne_bot_iff.mp hp
  have hunit : (![1, 0] : Fin 2 → K) ∈ P ∧ (![0, 1] : Fin 2 → K) ∈ P := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h
        apply hn
        ext i
        fin_cases i <;> simp [h0, h]
      have h01 := all_matrices_preserve K q ε hq hε P hA hB e01 v hv
      have h11 := all_matrices_preserve K q ε hq hε P hA hB e11 v hv
      constructor
      · have he : (v 1)⁻¹ • (scalarExtension K e01 *ᵥ v) = ![1, 0] := by
          ext i
          fin_cases i <;> simp [e01, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            smul_eq_mul, h1]
        exact he ▸ P.smul_mem ((v 1)⁻¹) h01
      · have he : (v 1)⁻¹ • (scalarExtension K e11 *ᵥ v) = ![0, 1] := by
          ext i
          fin_cases i <;> simp [e11, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            smul_eq_mul, h1]
        exact he ▸ P.smul_mem ((v 1)⁻¹) h11
    · have h00 := all_matrices_preserve K q ε hq hε P hA hB e00 v hv
      have h10 := all_matrices_preserve K q ε hq hε P hA hB e10 v hv
      constructor
      · have he : (v 0)⁻¹ • (scalarExtension K e00 *ᵥ v) = ![1, 0] := by
          ext i
          fin_cases i <;> simp [e00, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            smul_eq_mul, h0]
        exact he ▸ P.smul_mem ((v 0)⁻¹) h00
      · have he : (v 0)⁻¹ • (scalarExtension K e10 *ᵥ v) = ![0, 1] := by
          ext i
          fin_cases i <;> simp [e10, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            smul_eq_mul, h0]
        exact he ▸ P.smul_mem ((v 0)⁻¹) h10
  apply top_unique
  intro w _
  have hw : w = w 0 • (![1, 0] : Fin 2 → K) + w 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hw]
  exact P.add_mem (P.smul_mem _ hunit.1) (P.smul_mem _ hunit.2)

end Feit.G2PrincipalAbsoluteIrreducibilityR26

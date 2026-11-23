import Feit.FiniteModelLangGeneralWitnessR11
import Feit.E7MixedOriginalPrimeLeviR49

/-! Apply the registered Lang input to the SAME connected E6 point group,
then carry its witness through the actual inclusion into the E7 ambient group.
The positive Frobenius square and finite-model Domain are explicit structural
inputs. Neither a selected Lang witness nor the desired carrier is an input.
The final specialization uses the original two-factor Levi element c. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E7MixedOriginalLangWitnessR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigmaC : End G)
  {X : Type} [Group X] (C : Subgroup X)
  (eC : (base L ⟶ G.X) ≃* C) (sigma : X →* X)
  (hforward : ∀ x, (eC (pointEnd L sigmaC x) : X) = sigma (eC x))

include eC hforward

theorem same_positive_iterate (r : ℕ) (x : base L ⟶ G.X) :
    (eC ((pointEnd L sigmaC)^[r] x) : X) = sigma^[r] (eC x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', hforward, ih, Function.iterate_succ_apply']

/-- The selected phase j is used only to choose the actual Lang target. -/
theorem exists_in_original_subgroup (hLang : LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigmaC)
    (r : ℕ) (hr : 0 < r) (c : C) (m j : ℕ) :
    ∃ b : X, b ∈ C ∧ b⁻¹ * sigma^[r] b = ((c : X) ^ (m * j))⁻¹ := by
  obtain ⟨x, hx⟩ := FiniteModelLangGeneralWitnessR11.exists_lang_witness
    F L G sigmaC hLang hDomain r hr (eC.symm (c ^ (m * j)))
  have he := congrArg eC hx
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at he
  have hv := congrArg (fun y : C => (y : X)) he
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at hv
  rw [same_positive_iterate L G sigmaC C eC sigma hforward] at hv
  exact ⟨eC x, (eC x).property, hv⟩

/-- Literal input shape of the original finite Lang carrier, with c derived
from the same determinant-corrected SL3 factor. -/
theorem exists_for_original_c {E : Type} [Field E] [Algebra F E]
    (iota : E7MixedOriginalPrimeLeviR49.Levi F →* X)
    (hiota : Function.Injective iota) (hC : iota.range ≤ C)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ)
    (hLang : LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigmaC)
    (r : ℕ) (hr : 0 < r) (m j : ℕ) :
    ∃ b : X, b ∈ C ∧ b⁻¹ * sigma^[r] b =
      (((E7MixedOriginalPrimeLeviR49.c iota hiota basis d) ^ (m * j) :
        E7MixedOriginalPrimeLeviR49.lower iota basis d) : X)⁻¹ := by
  have hc : (E7MixedOriginalPrimeLeviR49.c iota hiota basis d : X) ∈ C := by
    rw [E7MixedOriginalPrimeLeviR49.c_val]
    exact hC ⟨_, rfl⟩
  simpa only [Subgroup.coe_pow] using
    exists_in_original_subgroup F L G sigmaC C eC sigma hforward hLang hDomain
      r hr ⟨E7MixedOriginalPrimeLeviR49.c iota hiota basis d, hc⟩ m j

#check same_positive_iterate
#check exists_in_original_subgroup
#check exists_for_original_c

end Feit.E7MixedOriginalLangWitnessR50

import Feit.CentralizerScalar
import Feit.VirtualFiberProductTensor

/-! The actual fibre tensor has the ratio scalar on the full centralizers. -/

noncomputable section
open scoped TensorProduct
namespace Feit.VirtualFiberProduct

variable {A B E V W : Type*} [Group A] [Group B] [Group E]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable (πA : A →* E) (πB : B →* E)
  (R : Representation ℂ A V) (S : Representation ℂ B W)
  [Representation.IsIrreducible (R.comp πA.ker.subtype)]
  [Representation.IsIrreducible (S.comp πB.ker.subtype)]

/-- The ratio is an actual unit, using the centralizer characters derived
from the two irreducible normal restrictions. -/
def centralizerRatio (cA : Subgroup.centralizer (πA.ker : Set A))
    (cB : Subgroup.centralizer (πB.ker : Set B)) : ℂˣ :=
  CentralizerScalar.character πA.ker R cA / CentralizerScalar.character πB.ker S cB

/-- On any fibre-product element whose components centralize the two kernels,
the actual tensor operator is the ratio scalar. This includes every diagonal
element of the manuscript's full common centralizer. -/
theorem tensorRepresentation_centralizer_scalar (d : Ambient πA πB)
    (hA : d.val.1 ∈ Subgroup.centralizer (πA.ker : Set A))
    (hB : d.val.2 ∈ Subgroup.centralizer (πB.ker : Set B)) :
    tensorRepresentation πA πB R S d =
      (centralizerRatio πA πB R S ⟨d.val.1, hA⟩ ⟨d.val.2, hB⟩ : ℂ) •
        (1 : Module.End ℂ (V ⊗[ℂ] Module.Dual ℂ W)) := by
  ext v f
  change tensorRepresentation πA πB R S d (v ⊗ₜ[ℂ] f) =
    (centralizerRatio πA πB R S ⟨d.val.1, hA⟩ ⟨d.val.2, hB⟩ : ℂ) • (v ⊗ₜ[ℂ] f)
  rw [tensorRepresentation_tmul,
    CentralizerScalar.representation_eq_scalar πA.ker R ⟨d.val.1, hA⟩,
    CentralizerScalar.dual_scalar πB.ker S ⟨d.val.2, hB⟩]
  simp [centralizerRatio, div_eq_mul_inv, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, mul_comm]

theorem tensorRepresentation_centralizer_trace (d : Ambient πA πB)
    (hA : d.val.1 ∈ Subgroup.centralizer (πA.ker : Set A))
    (hB : d.val.2 ∈ Subgroup.centralizer (πB.ker : Set B)) :
    (tensorRepresentation πA πB R S).character d =
      (Module.finrank ℂ (V ⊗[ℂ] Module.Dual ℂ W) : ℂ) *
        (centralizerRatio πA πB R S ⟨d.val.1, hA⟩ ⟨d.val.2, hB⟩ : ℂ) := by
  change LinearMap.trace ℂ _ (tensorRepresentation πA πB R S d) = _
  rw [tensorRepresentation_centralizer_scalar πA πB R S d hA hB]
  simp [mul_comm]

end Feit.VirtualFiberProduct

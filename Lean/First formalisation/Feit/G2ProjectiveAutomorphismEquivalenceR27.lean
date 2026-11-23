import Feit.G2SL2NormalizedAutomorphismsR27

/-! Every automorphism of the same native PSL(2,8) is inner followed by the
actual field action. Original fixed-G2 recognition remains separate. -/

noncomputable section
namespace Feit.G2ProjectiveAutomorphismEquivalenceR27
open G2F8CoefficientActionR26 G2FixedSixModelR26 G2ProjectiveSixModelR26
open G2ProjectiveAutomorphismEmbeddingR27 G2SL2AutomorphismNormalizationR27
open G2SL2NormalizedAutomorphismsR27

theorem exists_inner_field (α : MulAut PSL) :
    ∃ g : PSL, ∃ σ : Galois, α = MulAut.conj g * projectiveAction σ := by
  let β : MulAut SL := (MulAut.congr projectivizationEquiv).symm α
  obtain ⟨p, hu, hl⟩ := exists_normalized_automorphism β
  obtain ⟨σ, hσ⟩ := exists_field_automorphism (MulAut.conj p * β) hu hl
  have hb : β = MulAut.conj p⁻¹ * coefficientAction σ := by
    calc
      β = (MulAut.conj p)⁻¹ * (MulAut.conj p * β) :=
        (inv_mul_cancel_left _ _).symm
      _ = MulAut.conj p⁻¹ * coefficientAction σ := by rw [hσ, map_inv]
  refine ⟨projectivizationEquiv p⁻¹, σ, ?_⟩
  apply MulEquiv.ext
  intro x
  obtain ⟨g, rfl⟩ := projectivizationEquiv.surjective x
  change α (projectivizationEquiv g) = projectivizationEquiv p⁻¹ *
    projectiveAction σ (projectivizationEquiv g) * (projectivizationEquiv p⁻¹)⁻¹
  calc
    α (projectivizationEquiv g) = projectivizationEquiv (β g) := by
      change α (projectivizationEquiv g) = projectivizationEquiv
        (projectivizationEquiv.symm (α (projectivizationEquiv g)))
      rw [MulEquiv.apply_symm_apply]
    _ = projectivizationEquiv (p⁻¹ * coefficientAction σ g * (p⁻¹)⁻¹) :=
      congrArg projectivizationEquiv (congrArg (fun f : MulAut SL => f g) hb)
    _ = _ := by
      simp only [map_mul, map_inv]
      simp only [projectivizationEquiv_apply, projectiveAction_representative]

theorem automorphismEmbedding_surjective : Function.Surjective automorphismEmbedding := by
  intro α
  obtain ⟨g, σ, hα⟩ := exists_inner_field α
  refine ⟨⟨g, σ⟩, ?_⟩
  change MulAut.conj g * projectiveAction σ = α
  exact hα.symm

def automorphismEquiv : ProjectiveAmbient ≃* MulAut PSL :=
  MulEquiv.ofBijective automorphismEmbedding
    ⟨automorphismEmbedding_injective, automorphismEmbedding_surjective⟩

theorem automorphismEquiv_apply (a : ProjectiveAmbient) :
    automorphismEquiv a = automorphismEmbedding a := rfl

theorem automorphismEquiv_v : automorphismEquiv (ambientEquiv v) =
    MulAut.conj (projectivization (MatrixNormCarrier.unipotent (1 : F8))) :=
  automorphismEmbedding_v

theorem automorphismEquiv_z : automorphismEquiv (ambientEquiv z) =
    projectiveAction G2F8CoefficientActionR26.frobenius :=
  automorphismEmbedding_z

theorem exists_inner_frobenius (α : MulAut PSL) :
    ∃ g : PSL, ∃ n : ℕ, n < 3 ∧ α = MulAut.conj g *
      (projectiveAction G2F8CoefficientActionR26.frobenius) ^ n := by
  obtain ⟨g, σ, hα⟩ := exists_inner_field α
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (ZMod 2) F8).surjective σ
  refine ⟨g, i.val, ?_, ?_⟩
  · simpa only [GaloisField.finrank 2 (n := 3) (by decide)] using i.isLt
  · change G2F8CoefficientActionR26.frobenius ^ i.val = σ at hi
    rw [hα, ← hi, map_pow]

end Feit.G2ProjectiveAutomorphismEquivalenceR27

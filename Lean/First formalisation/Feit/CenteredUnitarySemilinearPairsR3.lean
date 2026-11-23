import Feit.CenteredUnitaryScalarPairsR3

/-! Actual semilinear isometries factor into an inner SU action and a
constructed automorphism preserving the source filtration and characters.
The isometry equation is literal; the GU ratio and determinant correction
are derived. This makes no assertion about full abstract automorphism groups. -/

noncomputable section
namespace Feit.CenteredUnitarySemilinearPairsR3
open CenteredUnitaryCorrectedGroupsR3 CenteredUnitaryScalarGroupsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryCayleyR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryCoefficientGroupsR3 CenteredHermitianFormCorrectionR3
open CenteredSignedDatumFrobeniusR3 CenteredStringHermitianR2
open QuadraticFiniteFieldTraceOneR2 CenteredUnitaryTraceHomR2
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3

section Gram
variable {I L : Type*} [Fintype I] [DecidableEq I] [Field L]

theorem transposeUnit_mul (σ : L ≃+* L) (a b : (Matrix I I L)ˣ) :
    transposeUnit σ (a * b) = transposeUnit σ b * transposeUnit σ a := by
  simp only [transposeUnit, map_mul, mul_inv_rev]

theorem transposeUnit_inv (σ : L ≃+* L) (a : (Matrix I I L)ˣ) :
    transposeUnit σ a⁻¹ = (transposeUnit σ a)⁻¹ := by
  simp only [transposeUnit, map_inv, inv_inv]

/-- Two actual isometries with the same source and target forms have a
unitary ratio, in the orientation required by semilinear conjugation. -/
theorem ratio_gram (σ : L ≃+* L) (H g T : (Matrix I I L)ˣ)
    (hg : transposeUnit σ g * H * g = transposeUnit σ T * H * T) :
    transposeUnit σ (g * T⁻¹) * H * (g * T⁻¹) = H := by
  rw [transposeUnit_mul, transposeUnit_inv]
  calc
    (transposeUnit σ T)⁻¹ * transposeUnit σ g * H * (g * T⁻¹) =
      (transposeUnit σ T)⁻¹ * (transposeUnit σ g * H * g) * T⁻¹ := by group
    _ = H := by rw [hg]; group

end Gram

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

theorem ratio_mem_unitary (g : (SourceMatrix K lengths)ˣ)
    (hg : (g.val.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths *
      g.val = transformedForm F K hquad lengths τ) :
    g * (scaleUnit F K hquad lengths τ)⁻¹ ∈ unitarySubgroup F K hquad lengths := by
  rw [mem_unitarySubgroup, isHUnitary_iff_gram _ _ _ _ _
    (g * (scaleUnit F K hquad lengths τ)⁻¹).isUnit]
  exact congrArg Units.val (ratio_gram (sigma F K hquad).toRingEquiv
    (hermitianUnit F K hquad lengths) g (scaleUnit F K hquad lengths τ)
    (Units.ext (hg.trans (scaleUnit_gram F K hquad lengths τ).symm)))

variable (hp : ∀ s, 0 < lengths s)

include hp in
/-- A literal semilinear Gram equation suffices to construct the SU factor
and actual norm-one block coordinates. -/
theorem exists_semilinear_scalar_factor (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : (SourceMatrix K lengths)ˣ)
    (hg : (g.val.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths *
      g.val = transformedForm F K hquad lengths τ) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ c : S → normOneUnits F K hquad,
        g = n.val * normOneScalarHom F K hquad lengths c * scaleUnit F K hquad lengths τ := by
  let h : unitarySubgroup F K hquad lengths :=
    ⟨g * (scaleUnit F K hquad lengths τ)⁻¹, ratio_mem_unitary F K hquad lengths τ g hg⟩
  obtain ⟨n, c, hc⟩ := exists_special_scalar_factor F K hquad lengths hp s₀ h₀ h
  refine ⟨n, c, ?_⟩
  have he := congrArg (fun x => x * scaleUnit F K hquad lengths τ) hc
  simpa only [h, mul_assoc, inv_mul_cancel, mul_one] using he

variable (c : S → normOneUnits F K hquad)

def residualUnits : MulAut (SourceMatrix K lengths)ˣ :=
  (correctedUnits F K hquad lengths τ).trans (scalarConjugation F K hquad lengths c)

include hp in
theorem residual_mem_filtration_iff (a : ℤ) (ha : 0 < a)
    (u : (SourceMatrix K lengths)ˣ) :
    residualUnits F K hquad lengths τ c u ∈ unitaryFiltration F K hquad lengths a ha ↔
      u ∈ unitaryFiltration F K hquad lengths a ha := by
  change scalarConjugation F K hquad lengths c (correctedUnits F K hquad lengths τ u) ∈ _ ↔ _
  rw [scalar_mem_filtration_iff F K hquad lengths c hp,
    corrected_mem_filtration_iff]

def residualFiltration (a : ℤ) (ha : 0 < a) :
    MulAut (unitaryFiltration F K hquad lengths a ha) :=
  (correctedFiltration F K hquad lengths τ a ha).trans
    (scalarFiltration F K hquad lengths c hp a ha)

@[simp] theorem residualFiltration_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (residualFiltration F K hquad lengths τ hp c a ha u).val =
      residualUnits F K hquad lengths τ c u.val := rfl

def residualSpecialUnitary : MulAut (specialUnitarySubgroup F K hquad lengths) :=
  (correctedSpecialUnitary F K hquad lengths τ).trans
    (scalarSpecialUnitary F K hquad lengths c hp)

@[simp] theorem residualSpecialUnitary_val (u : specialUnitarySubgroup F K hquad lengths) :
    (residualSpecialUnitary F K hquad lengths τ hp c u).val =
      residualUnits F K hquad lengths τ c u.val := rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (σ : F ≃ₐ[ZMod p] F)
    (hστ : ∀ a : F, τ (algebraMap F K a) = algebraMap F K (σ a))

include hστ in
theorem theta_invariant (u : second F K hquad lengths) :
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
      (residualFiltration F K hquad lengths τ hp c 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u := by
  simp only [residualFiltration, MulEquiv.trans_apply]
  rw [CenteredUnitaryScalarPairsR3.theta_invariant]
  exact CenteredUnitaryCorrectedCharactersR3.theta_invariant F K hquad lengths τ p σ hστ u

include hστ in
theorem eta_invariant (u : upper F K hquad lengths) :
    eta F K hquad lengths p (residualFiltration F K hquad lengths τ hp c 1 zero_lt_one u) =
      eta F K hquad lengths p u := by
  simp only [residualFiltration, MulEquiv.trans_apply]
  rw [CenteredUnitaryScalarPairsR3.eta_invariant]
  exact CenteredUnitaryCorrectedCharactersR3.eta_invariant F K hquad lengths τ p σ hστ u

include hστ in
/-- Every actual semilinear isometry has an inner-SU factor and an actual
pair-preserving residual automorphism. The field diagram is ordinary scalar
compatibility, not a character-invariance assumption. -/
theorem exists_semilinear_pair_factor (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : (SourceMatrix K lengths)ˣ)
    (hg : (g.val.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths *
      g.val = transformedForm F K hquad lengths τ) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ c : S → normOneUnits F K hquad,
        g = n.val * normOneScalarHom F K hquad lengths c * scaleUnit F K hquad lengths τ ∧
        (∀ u : (SourceMatrix K lengths)ˣ,
          g * unitsEquiv K lengths τ u * g⁻¹ =
            n.val * residualUnits F K hquad lengths τ c u * n.val⁻¹) ∧
        (∀ a (ha : 0 < a) (u : (SourceMatrix K lengths)ˣ),
          residualUnits F K hquad lengths τ c u ∈ unitaryFiltration F K hquad lengths a ha ↔
            u ∈ unitaryFiltration F K hquad lengths a ha) ∧
        (∀ u : second F K hquad lengths,
          CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
            (residualFiltration F K hquad lengths τ hp c 2 (by decide) u) =
              CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u) ∧
        (∀ u : upper F K hquad lengths,
          eta F K hquad lengths p (residualFiltration F K hquad lengths τ hp c 1 zero_lt_one u) =
            eta F K hquad lengths p u) := by
  obtain ⟨n, c, hc⟩ := exists_semilinear_scalar_factor F K hquad lengths τ hp s₀ h₀ g hg
  refine ⟨n, c, hc, ?_, residual_mem_filtration_iff F K hquad lengths τ hp c,
    theta_invariant F K hquad lengths τ hp c p σ hστ,
    eta_invariant F K hquad lengths τ hp c p σ hστ⟩
  intro u
  rw [hc]
  change _ = n.val * (normOneScalarHom F K hquad lengths c *
    (scaleUnit F K hquad lengths τ * unitsEquiv K lengths τ u *
      (scaleUnit F K hquad lengths τ)⁻¹) * (normOneScalarHom F K hquad lengths c)⁻¹) * n.val⁻¹
  group

end Feit.CenteredUnitarySemilinearPairsR3



import Feit.IsotypicActionTraceR2
import Feit.CoprimeMultiplicityGaloisR2
import Feit.CyclotomicCharacterMatrixReturn
import Feit.OrdinaryFixedRealizationR2

/-! Actual coefficient returns for the selector isotypic action. A single
upper extension return forces the lower trace return through the proved
weighted projector formula. The two coefficient intertwiners are then
constructed by descent of actual complex character equivalences. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SelectorCyclotomicReturnsR2

open IsotypicSubspaceTransportR2 IsotypicStabilizerTraceR2

section Models
variable {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def model (R : Representation ℂ G V) [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput G) := (hG.realise (ordinaryRealization R)).representation

theorem model_character (R : Representation ℂ G V) [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput G) (g : G) :
    ((model R hG).character g : ℂ) = R.character g := by
  rw [model, (hG.realise (ordinaryRealization R)).affords, ordinaryRealization_character]

def modelEquiv (R : Representation ℂ G V) [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput G) : Representation.Equiv R
      (coordinateScalarExtension cyclotomicClosure.subtype (model R hG)) :=
  (coordinateRepresentationEquiv R).trans (hG.realise (ordinaryRealization R)).equivalence

omit [Finite G] in
theorem model_irreducible (R : Representation ℂ G V) [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput G) : Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype (model R hG)) :=
  isIrreducible_of_representationEquiv (modelEquiv R hG).symm

omit [Finite G] in
/-- Actual scalar operators transport to these same fixed coefficient models. -/
theorem model_scalar (R : Representation ℂ G V) [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput G) (g : G) (z : cyclotomicClosureˣ)
    (hz : R g = ((z : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ V)) :
    model R hG g = (z : cyclotomicClosure) •
      (1 : Module.End cyclotomicClosure (Fin (ordinaryRealization R).degree → cyclotomicClosure)) := by
  apply OrdinaryFixedRealizationR2.scalar (ordinaryRealization R) hG g z
  exact OrdinaryFixedRealizationR2.scalar_of_equiv (coordinateRepresentationEquiv R) g
    ((z : cyclotomicClosure) : ℂ) hz

end Models

section Returns
variable {G Ω V : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance (U : Subgroup G) : Fintype U := Fintype.ofFinite U

/-- The actual projector action has one common coefficient return with its
upper extension, for the two fixed published coefficient models. -/
theorem common_return (ρ : Representation ℂ G V) (U : Subgroup G) (η : Irr U)
    (j : G →* Ω) (N H : Subgroup Ω) [N.Normal]
    (hj : ∀ g : G, j g ∈ N) (X : Representation ℂ Ω V)
    (hX : ∀ g : G, X (j g) = ρ g) (a : H →* MulAut U)
    (hη : ∀ (h : H) (u : U), η (a h u) = η u)
    (hR : ∀ (h : H) (u : U), X h * ρ u = ρ (a h u) * X h)
    [Representation.IsIrreducible X]
    [Representation.IsIrreducible (X.comp N.subtype)]
    [Representation.IsIrreducible
      (actionRepresentation ρ U η (X.comp H.subtype) a hη hR)]
    (hΩ : BrauerRealisationInput Ω) (hH : BrauerRealisationInput H)
    (K : IntermediateField ℚ ℂ)
    (hnormal : characterField (Representation.character (X.comp N.subtype)) ≤ K) (heta : η.field ≤ K)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure K σ) :
    Nonempty (CyclotomicCommonReturn N H (model X hΩ)
      (model (actionRepresentation ρ U η (X.comp H.subtype) a hη hR) hH) σ) := by
  let Y := actionRepresentation ρ U η (X.comp H.subtype) a hη hR
  let R₀ := model X hΩ
  let S₀ := model Y hH
  let θ := ordinaryRealization (X.comp N.subtype)
  let ξ := ordinaryRealization X
  have hext (n : N) : ξ.character n = θ.character n := by
    simp only [ξ, θ, ordinaryRealization_character]
    rfl
  have hθ : θ.field ≤ K := by
    change characterField (ordinaryRealization (X.comp N.subtype)).character ≤ K
    rw [ordinaryRealization_character]
    exact hnormal
  obtain ⟨b, hb⟩ := CoprimeMultiplicityGaloisR2.exists_ordinary_return N θ ξ hext hΩ σ
    (fun x hx => hσ x (hθ hx))
  let δ := LinearCharacterGalois.closure b
  have upper (g : Ω) : σ (R₀.character g) =
      (δ (QuotientGroup.mk' N g) : cyclotomicClosure) * R₀.character g := by
    have he := congrArg (fun χ : Irr Ω => χ g) hb
    rw [Irr.galoisConjugate_apply, Irr.twist_apply] at he
    have hv : (Irr.ofOrdinary ξ).closureValue g = R₀.character g := by
      apply Subtype.ext
      rw [Irr.closureValue_coe, Irr.coe_ofOrdinary]
      exact ((hΩ.realise ξ).affords g).symm
    rw [hv] at he
    apply Subtype.ext
    simpa only [IntermediateField.coe_mul, δ, LinearCharacterGalois.closure_coe,
      MonoidHom.comp_apply, R₀, model_character, ξ, Irr.coe_ofOrdinary, ordinaryRealization_character] using he
  have eta_fixed (u : U) : σ (η.closureValue u) = η.closureValue u := by
    apply hσ
    apply heta
    rw [Irr.closureValue_coe]
    exact mem_characterField (η : U → ℂ) u
  have formula (h : H) : S₀.character h =
      η.closureValue 1 / (Nat.card U : cyclotomicClosure) *
        ∑ u : U, η.closureValue u⁻¹ * R₀.character (h * j u) := by
    apply Subtype.ext
    have hnat : ((Nat.card U : cyclotomicClosure) : ℂ) = (Nat.card U : ℂ) :=
      map_natCast cyclotomicClosure.subtype _
    simp only [IntermediateField.coe_mul, IntermediateField.coe_div,
      hnat, IntermediateField.coe_sum, Irr.closureValue_coe,
      S₀, R₀, model_character]
    exact IsotypicActionTraceR2.character_formula_of_extension ρ U η j X hX H a hη hR h
  have lower (h : H) : σ (S₀.character h) =
      (δ (QuotientGroup.mk' N (h : Ω)) : cyclotomicClosure) * S₀.character h := by
    rw [formula, map_mul, map_div₀, map_natCast, eta_fixed, map_sum]
    have hq (u : U) : QuotientGroup.mk' N ((h : Ω) * j u) =
        QuotientGroup.mk' N (h : Ω) := by
      have hu : QuotientGroup.mk' N (j (u : G)) = 1 :=
        (QuotientGroup.eq_one_iff (j (u : G))).mpr (hj u)
      rw [map_mul, hu, mul_one]
    simp only [map_mul, eta_fixed, upper, hq]
    calc
      _ = (η.closureValue 1 / (Nat.card U : cyclotomicClosure)) *
          ((δ (QuotientGroup.mk' N (h : Ω)) : cyclotomicClosure) *
            ∑ u : U, η.closureValue u⁻¹ * R₀.character (h * j u)) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by ring
  let := model_irreducible X hΩ
  let := model_irreducible Y hH
  obtain ⟨T, hT⟩ := exists_cyclotomic_matrix_return R₀ σ
    (δ.comp (QuotientGroup.mk' N)) upper
  obtain ⟨S, hS⟩ := exists_cyclotomic_matrix_return S₀ σ
    (δ.comp ((QuotientGroup.mk' N).comp H.subtype)) lower
  exact ⟨⟨δ, T, S, hT, hS⟩⟩

end Returns
end Feit.SelectorCyclotomicReturnsR2




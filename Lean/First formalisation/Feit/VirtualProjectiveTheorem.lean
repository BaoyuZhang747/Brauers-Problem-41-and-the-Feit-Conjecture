import Feit.VirtualProjectiveCoverExtensions
import Feit.InvariantProjectiveCommonFactors
import Feit.LowerCocycleLinearization
import Feit.CharacterExtensionQuotientComparison

/-!
# The finite common-cover virtual-character proposition

Round08 `exc:virtual-projective`. Character invariance constructs the actual
determinant-normalized projective operators and their finite scalar factors.
The resulting common central cover supports genuine irreducible extensions.
Inflating the prescribed virtual character preserves its literal pairing,
and the checked centralizer theorem supplies the final pair simultaneously.

The existential cocycle and finite coefficient group are constructed outputs,
not hypotheses. The only published input is the explicit universal finite-group
Brauer realization family, needed for Galois actions on the constructed group.
-/

noncomputable section
namespace Feit.VirtualProjective
open CentralCocycleExtension
open InvariantCharacterIntertwiners

universe u
variable {A : Type u} [Group A] [Finite A]

/-- The complete projective variant on an actual finite central cocycle cover. -/
theorem exists_finite_central_cover
    (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H = ⊤) (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (hproper : N ⊓ H < N)
    (χ : Irr N) (θ : Irr (N.subgroupOf H))
    (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
    (hinv₀ : ∀ h : H, ∀ m : N.subgroupOf H,
      θ (conjugationAction (N.subgroupOf H) h m) = θ m)
    (hfields : χ.field ≤ θ.field)
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (hvalues : ∀ q, VirtualCharacter.character β q ∈ θ.field)
    (hpairing : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) β)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => χ x.1 * star (θ x.2)) = 1)
    (hBrauer : ∀ (G : Type u) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (A ⧸ N) Z,
        Function.Surjective (projection N α) ∧
        Function.Injective (normalInclusion N α) ∧
        (∀ n : N, projection N α (normalInclusion N α n) = (n : A)) ∧
        lower N α H = H.comap (projection N α) ∧
        normal N α ⊔ lower N α H = ⊤ ∧
        normal N α ⊓ lower N α H = (H.subgroupOf N).map (normalInclusion N α) ∧
        normal N α ⊓ lower N α H < normal N α ∧
        (projection N α).ker ≤ Subgroup.center (Extension N α) ∧
        Subgroup.centralizer (normal N α : Set (Extension N α)) =
          (Subgroup.centralizer (N : Set A)).comap (projection N α) ∧
        Subgroup.centralizer (normal N α : Set (Extension N α)) ≤ lower N α H ∧
        ∃ X : Irr (Extension N α), ∃ Y : Irr (lower N α H),
          (∀ n : N, X (normalInclusion N α n) = χ n) ∧
          (∀ m : N.subgroupOf H, Y (lowerNormalInclusion N α H m) = θ m) ∧
          (∀ c : Subgroup.centralizer (normal N α : Set (Extension N α)),
            X c.val / X 1 =
              Y ⟨c.val, centralizer_normal_le_lower N α H hC c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure θ.field σ →
            ∃ a : (Extension N α ⧸ normal N α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (Extension N α)) σ X =
                X.twist (a.comp (QuotientGroup.mk' (normal N α))) ∧
              Irr.galoisConjugate (hBrauer (lower N α H)) σ Y =
                Y.twist (a.comp ((QuotientGroup.mk' (normal N α)).comp (lower N α H).subtype))) := by
  let ρ := χ.realization.representation
  let τ := θ.realization.representation
  let : Representation.IsIrreducible ρ := χ.realization.irreducible
  let : Representation.IsIrreducible τ := θ.realization.irreducible
  let : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩
  let : Nonempty (Fin θ.realization.dimension) := ⟨⟨0, θ.realization.degree_pos⟩⟩
  have hρ : ∀ a : A, ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n := by
    intro a n
    change χ.realization.character (conjugationAction N a n) = χ.realization.character n
    rw [χ.realization_character]
    exact hinv a n
  have hτ : ∀ h : H, ∀ m : N.subgroupOf H,
      τ.character (conjugationAction (N.subgroupOf H) h m) = τ.character m := by
    intro h m
    change θ.realization.character (conjugationAction (N.subgroupOf H) h m) =
      θ.realization.character m
    rw [θ.realization_character]
    exact hinv₀ h m
  let e := CharacterExtensions.commonQuotientEquiv N H hcover
  let μ := InvariantProjectiveCommonFactors.Coefficients N (N.subgroupOf H) ρ τ hρ hτ e
  let : Finite μ := InvariantProjectiveCommonFactors.coefficients_finite
    N (N.subgroupOf H) ρ τ hρ hτ e
  let α₁ := InvariantProjectiveCommonFactors.upperFactor N (N.subgroupOf H) ρ τ hρ hτ e
  let α₂ := InvariantProjectiveCommonFactors.lowerFactor N (N.subgroupOf H) ρ τ hρ hτ e
  let ι := InvariantProjectiveCommonFactors.coefficientInclusion N (N.subgroupOf H) ρ τ hρ hτ e
  let α := α₁.prod α₂
  let ι₁ : (μ × μ) →* ℂˣ := ι.comp (MonoidHom.fst μ μ)
  let ι₂ : (μ × μ) →* ℂˣ := ι.comp (MonoidHom.snd μ μ)
  let P := projective N ρ hρ
  let P₀ := projective (N.subgroupOf H) τ hτ
  have hP1 : P 1 = 1 := projective_one N ρ hρ
  have hP₀1 : P₀ 1 = 1 := projective_one (N.subgroupOf H) τ hτ
  have hPmul : ∀ a b : A, P a * P b =
      CyclicIrreducibleExtension.scalarUnit
        (ι₁ (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b) :=
    InvariantProjectiveCommonFactors.upper_mul N (N.subgroupOf H) ρ τ hρ hτ e
  have hP₀mul : ∀ a b : H, P₀ a * P₀ b =
      CyclicIrreducibleExtension.scalarUnit
        (ι₂ (α (QuotientGroup.mk' N (a : A)) (QuotientGroup.mk' N (b : A)))) * P₀ (a * b) := by
    intro a b
    change P₀ a * P₀ b = CyclicIrreducibleExtension.scalarUnit
      (ι (α₂ (QuotientGroup.mk' N (a : A)) (QuotientGroup.mk' N (b : A)))) * P₀ (a * b)
    have hh := InvariantProjectiveCommonFactors.lower_mul N (N.subgroupOf H) ρ τ hρ hτ e a b
    simpa only [e, CharacterExtensions.commonQuotientEquiv_mk] using hh
  have hPN : ∀ n : N, P (n : A) = ρ.asGroupHom n := projective_normal N ρ hρ
  have hP₀M : ∀ m : N.subgroupOf H, P₀ (m : H) = τ.asGroupHom m :=
    projective_normal (N.subgroupOf H) τ hτ
  have hexX : ∃ X0 : Irr (Extension N α), ∀ n : N,
      X0 (normalInclusion N α n) = χ n := by
    refine ⟨CocycleLinearization.character N α ι₁ P hP1 hPmul ρ hPN, fun n => ?_⟩
    rw [CocycleLinearization.character_normal]
    exact congrFun χ.realization_character n
  have hexY : ∃ Y : Irr (lower N α H), ∀ m : N.subgroupOf H,
      Y (lowerNormalInclusion N α H m) = θ m := by
    refine ⟨CocycleLinearization.lowerCharacter N α H ι₂ P₀ hP₀1 hP₀mul τ hP₀M, fun m => ?_⟩
    rw [CocycleLinearization.lowerCharacter_normal]
    exact congrFun θ.realization_character m
  refine ⟨μ × μ, inferInstance, inferInstance, α,
    projection_surjective N α, normalInclusion_injective N α,
    projection_normalInclusion N α, rfl, normal_sup_lower N α H hcover,
    normal_inf_lower N α H, ?_, projection_kernel_central N α, centralizer_normal N α,
    centralizer_normal_le_lower N α H hC, ?_⟩
  · refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hNH : N ≤ H := by
      intro n hn
      have hp : normalInclusion N α ⟨n, hn⟩ ∈ normal N α ⊓ lower N α H := by
        rw [heq]
        exact ⟨⟨n, hn⟩, rfl⟩
      exact hp.2
    exact hproper.ne (inf_eq_left.mpr hNH)
  · exact extensions_on_cover N α H hcover hC χ θ hexX hexY hfields β hvalues hpairing hBrauer

end Feit.VirtualProjective

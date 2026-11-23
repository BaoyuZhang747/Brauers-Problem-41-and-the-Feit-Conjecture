import Feit.InvariantCyclotomicSystemReturnsR2
import Feit.SourceOddDualitySystemsR2

/-! Literal source specialization of the initial individual projective
returns and full-centralizer scalars. All matrices are the fixed systems
constructed from the original invariant chi and beta. The only external
realization inputs are published Brauer realizations of the actual covers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceOddDualityReturnsR2

open ProjectiveMatrixDuality SourceOddDualitySystemsR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))
  (hcover : N ⊔ H = ⊤)
  (hχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (hβ : ∀ h : H, ∀ m : (N ⊓ H : Subgroup A),
    β (CoprimeMultiplicitySourceGeometryR2.intersectionAction N H h m) = β m)

local instance : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
local instance : Representation.IsIrreducible (lowerOrdinary N H β).representation :=
  (lowerOrdinary N H β).irreducible
local instance : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩
local instance : Nonempty (Fin (lowerOrdinary N H β).dimension) :=
  ⟨⟨0, (lowerOrdinary N H β).degree_pos⟩⟩

local notation "ρ" => χ.realization.representation
local notation "τ" => OrdinaryIrreducibleCharacter.representation (lowerOrdinary N H β)
local notation "e" => CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hcover
local notation "hi" => upperInvariant N χ hχ
local notation "hj" => lowerInvariant N H β hβ

variable (hA : BrauerRealisationInput (UpperCover N H χ β hcover hχ hβ))
  (hB : BrauerRealisationInput (LowerCover N H χ β hcover hχ hβ))

local notation "X" => upper N H χ β hcover hχ hβ hA
local notation "Y" => lower N H χ β hcover hχ hβ hB
local notation "d" => Module.finrank ℂ (Fin χ.realization.dimension → ℂ)
local notation "d₀" => Module.finrank ℂ
  (Fin (OrdinaryIrreducibleCharacter.dimension (lowerOrdinary N H β)) → ℂ)

/-- The actual fixed upper matrix is scalar on the whole original
centralizer. Its scalar is constructed in the same cyclotomic closure. -/
abbrev upperScalar := InvariantCyclotomicSystemReturnsR2.upperCentralScalar
  N (N.subgroupOf H) ρ τ hi hj e hA

/-- The same original centralizer acts in the lower group through its actual
inclusion. No scalar or representation matching premise is used. -/
def lowerScalar (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (z : Subgroup.centralizer (N : Set A)) : cyclotomicClosureˣ :=
  InvariantCyclotomicSystemReturnsR2.lowerCentralScalar
    N (N.subgroupOf H) ρ τ hi hj e hB (centralizerToSubgroupOf N H hC z)

theorem upperScalar_spec (z : Subgroup.centralizer (N : Set A)) :
    X z.val = scalar (upperScalar N H χ β hcover hχ hβ hA z) :=
  InvariantCyclotomicSystemReturnsR2.upperCentralScalar_spec
    N (N.subgroupOf H) ρ τ hi hj e hA z

theorem lowerScalar_spec (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (z : Subgroup.centralizer (N : Set A)) :
    Y ⟨z.val, hC z.property⟩ = scalar (lowerScalar N H χ β hcover hχ hβ hB hC z) :=
  InvariantCyclotomicSystemReturnsR2.lowerCentralScalar_spec
    N (N.subgroupOf H) ρ τ hi hj e hB (centralizerToSubgroupOf N H hC z)

@[simp] theorem upperScalar_one : upperScalar N H χ β hcover hχ hβ hA 1 = 1 :=
  InvariantCyclotomicSystemReturnsR2.upperCentralScalar_one
    N (N.subgroupOf H) ρ τ hi hj e hA

@[simp] theorem lowerScalar_one (hC : Subgroup.centralizer (N : Set A) ≤ H) :
    lowerScalar N H χ β hcover hχ hβ hB hC 1 = 1 := by
  simp only [lowerScalar, map_one, InvariantCyclotomicSystemReturnsR2.lowerCentralScalar_one]

/-- For every coefficient automorphism fixing the original beta field, both
individual normalized returns exist on the original quotient A/N. The upper
and lower systems in this statement were fixed before sigma was chosen. -/
theorem paired_returns (hfields : χ.field ≤ β.field)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure β.field σ) :
    ∃ u v : A ⧸ N → cyclotomicClosureˣ,
      ∃ S : (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ,
      ∃ T : (Matrix (Fin d₀) (Fin d₀) cyclotomicClosure)ˣ,
        u 1 = 1 ∧ v 1 = 1 ∧
        (∀ a, coefficient σ.toRingEquiv (X a) =
          scalar (u (QuotientGroup.mk' N a)) * MulAut.conj S (X a)) ∧
        (∀ b : H, coefficient σ.toRingEquiv (Y b) =
          scalar (v (QuotientGroup.mk' N b.val)) * MulAut.conj T (Y b)) := by
  apply InvariantCyclotomicSystemReturnsR2.paired_returns
    N (N.subgroupOf H) ρ τ hi hj e hA hB β.field ?_ ?_ σ hσ
  · rw [upper_character_field]
    exact hfields
  · rw [lower_character_field]

end Feit.SourceOddDualityReturnsR2

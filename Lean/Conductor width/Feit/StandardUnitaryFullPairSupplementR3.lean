import Feit.StandardUnitaryQuotientGenerationInputR3
import Feit.CenteredStandardUnitarySupplementR3
import Feit.CharacterPairSupplementR3

/-! Conditional use of the separately reviewed general projective unitary
generation input. Perfectness proves faithful descent, so quotient-image
generation gives actual standard-SU generation. The already constructed
pair supplement then holds for full automorphisms and for the actual
stabilizer of any original irreducible. No inhabitant of the published
input is constructed and no new manuscript conclusion is assumed. -/

noncomputable section
namespace Feit.StandardUnitaryFullPairSupplementR3
open StandardUnitaryQuotientGenerationInputR3 StandardSpecialUnitaryAutomorphismsR3
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryPairR3
open CenteredStandardUnitarySupplementR3 SelectorAutomorphismGeometryR2

variable (hKL : QuotientGenerationInput)
    (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

include hKL in
theorem generated_eq_top (n : ℕ) [Group.IsPerfect (SU F K hquad n)]
    [IsSimpleGroup (centralQuotient F K hquad n)] (hn : 3 ≤ n) :
    generated F K hquad n = ⊤ := by
  apply top_unique
  intro α _
  have hmap := hKL F K hquad n hn
  have hm : quotientAutomorphismHom F K hquad n α ∈
      (generated F K hquad n).map (quotientAutomorphismHom F K hquad n) := by
    rw [hmap]
    exact Subgroup.mem_top _
  obtain ⟨β, hβ, he⟩ := hm
  have hinj : Function.Injective (quotientAutomorphismHom F K hquad n) :=
    CenterQuotientAutomorphisms.automorphismHom_injective _ _ _
  have hβα : β = α := hinj he
  exact hβα ▸ hβ

variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    [Group.IsPerfect (SU F K hquad (∑ s, lengths s))]
    [IsSimpleGroup (centralQuotient F K hquad (∑ s, lengths s))]
    (hn : 3 ≤ ∑ s, lengths s) (hp : ∀ s, 0 < lengths s)
    (s₀ : S) (h₀ : lengths s₀ = 1)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

include hKL hn hp h₀ in
theorem full_innerProduct :
    InnerProduct (⊤ : Subgroup (MulAut (SU F K hquad (∑ s, lengths s))))
      (pair F K hquad lengths p) := by
  have h := innerProduct_generated F K hquad lengths hp s₀ h₀ p
  rw [generated_eq_top hKL F K hquad (∑ s, lengths s) hn] at h
  exact h

include hKL hn hp h₀ in
/-- Exact selector stabilizers of the original irreducible and the same
constructed Heisenberg character, with residual character fixedness derived. -/
theorem character_innerProduct (χ : Irr (SU F K hquad (∑ s, lengths s))) :
    InnerProduct (SelectorStabilizerGeometryR2.automorphisms χ)
      (SelectorStabilizerGeometryR2.lowerAutomorphisms χ
        (upperImage F K hquad lengths) (upperEta F K hquad lengths p)) :=
  CharacterPairSupplementR3.character_innerProduct
    (upperImage F K hquad lengths) (upperEta F K hquad lengths p)
      (full_innerProduct hKL F K hquad lengths hn hp s₀ h₀ p) χ

include hKL hn hp h₀ in
theorem character_normal_sup_lower (χ : Irr (SU F K hquad (∑ s, lengths s))) :
    normal (SelectorStabilizerGeometryR2.automorphisms χ) ⊔
      lower (SelectorStabilizerGeometryR2.automorphisms χ)
        (SelectorStabilizerGeometryR2.lowerAutomorphisms χ
          (upperImage F K hquad lengths) (upperEta F K hquad lengths p)) = ⊤ :=
  CharacterPairSupplementR3.character_normal_sup_lower
    (upperImage F K hquad lengths) (upperEta F K hquad lengths p)
      (full_innerProduct hKL F K hquad lengths hn hp s₀ h₀ p) χ

end Feit.StandardUnitaryFullPairSupplementR3

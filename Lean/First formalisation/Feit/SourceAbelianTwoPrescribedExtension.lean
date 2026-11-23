import Feit.SourceAbelianTwoRealExtension
import Feit.AbelianCharacterExtensionRestriction

/-! The opening construction in `abelian_two_detector.tex`, lines 4--33.
The literal quotient of N semidirect (O times P) by N is O times P.
Actual quotient lines correct any given extension of rho to the prescribed
middle extension. Odd duality constructs the unique real middle extension,
proves it rational, and the same correction then extends it to the ambient
group. The source's initial extendibility of rho remains the only extension
existence input. -/

noncomputable section
namespace Feit.AbelianTwoSemidirectGeometry

open SemidirectProduct CharacterExtensions
open scoped IsMulCommutative

variable {N O P : Type*} [Group N] [Group O] [Group P]
  (φ : O × P →* MulAut N)

def normalQuotientEquiv : Ambient φ ⧸ normalN φ ≃* O × P :=
  QuotientGroup.quotientKerEquivOfRightInverse
    (SemidirectProduct.rightHom : Ambient φ →* O × P) SemidirectProduct.inr (fun _ => rfl)

instance [IsCyclic O] [IsMulCommutative P] : IsMulCommutative (Ambient φ ⧸ normalN φ) := by
  let : CommGroup O := IsCyclic.commGroup
  apply IsMulCommutative.of_comm
  intro x y
  apply (normalQuotientEquiv φ).injective
  simp [mul_comm]

/-- The literal direct-product restriction of lines onto O is onto. -/
theorem odd_line_restriction_surjective :
    Function.Surjective (fun ν : O × P →* ℂˣ => ν.comp (MonoidHom.inl O P)) := by
  intro ν
  exact ⟨ν.comp (MonoidHom.fst O P), rfl⟩

variable [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
  (ρ : Irr N) (X₀ : CharacterExtensions (normalN φ) (bottomCharacter φ ρ))

/-- Any prescribed middle extension is obtained by twisting the actual
initial ambient extension by a genuine line of the actual abelian quotient. -/
theorem exists_twist_with_prescribed_middle (α : Irr (middleL φ))
    (hαρ : ∀ n : normalN φ,
      α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) :
    ∃ ν : Ambient φ ⧸ normalN φ →* ℂˣ,
      restriction (normalN φ) (bottomCharacter φ ρ) (middleL φ)
        (normalN_le_middleL φ) (ν • X₀) = middleExtensionOfNormalValues φ ρ α hαρ :=
  AbelianCharacterExtensionRestriction.exists_twist_restriction_eq
    (normalN φ) (bottomCharacter φ ρ) (middleL φ) (normalN_le_middleL φ)
    X₀ (middleExtensionOfNormalValues φ ρ α hαρ)

include X₀ in
theorem nonempty_prescribed_middle_extension (α : Irr (middleL φ))
    (hαρ : ∀ n : normalN φ,
      α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) :
    Nonempty (CharacterExtensions (middleL φ) α) :=
  AbelianCharacterExtensionRestriction.nonempty_prescribed_extension
    (normalN φ) (bottomCharacter φ ρ) (middleL φ) (normalN_le_middleL φ) X₀ α hαρ

include X₀ in
theorem prescribed_middle_invariant (α : Irr (middleL φ))
    (hαρ : ∀ n : normalN φ,
      α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n)
    (a : Ambient φ) (l : middleL φ) :
    α (conjugationAction (middleL φ) a l) = α l := by
  let X := Classical.choice (nonempty_prescribed_middle_extension φ ρ X₀ α hαρ)
  rw [← X.property (conjugationAction (middleL φ) a l), ← X.property l]
  exact X.val.apply_conj l a

include X₀ in
/-- The source's unique real middle character and an ambient extension of
that character are both constructed from the assumed extension of rho.
Rationality of the middle character is an output of odd duality. -/
theorem exists_unique_real_middle_with_extension
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL φ))
    (hrational : ρ.field = ⊥) :
    ∃ α : Irr (middleL φ),
      (∀ l : middleL φ, star (α l) = α l) ∧ α.field = ⊥ ∧
      (∀ n : normalN φ,
        α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) ∧
      Nonempty (CharacterExtensions (middleL φ) α) ∧
      ∀ β : Irr (middleL φ), (∀ l : middleL φ, star (β l) = β l) →
        (∀ n : normalN φ,
          β ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) → β = α := by
  let θ := normalCharacter (normalN φ) (bottomCharacter φ ρ)
    (middleL φ) (normalN_le_middleL φ)
  let Y := restriction (normalN φ) (bottomCharacter φ ρ)
    (middleL φ) (normalN_le_middleL φ) X₀
  have hinv (a : middleL φ) (n : (normalN φ).subgroupOf (middleL φ)) :
      θ (conjugationAction ((normalN φ).subgroupOf (middleL φ)) a n) = θ n := by
    rw [← Y.property (conjugationAction ((normalN φ).subgroupOf (middleL φ)) a n),
      ← Y.property n]
    exact Y.val.apply_conj n a
  have hθreal (n : (normalN φ).subgroupOf (middleL φ)) : star (θ n) = θ n := by
    change star (normalCharacter (normalN φ) (bottomCharacter φ ρ)
      (middleL φ) (normalN_le_middleL φ) n) = _
    rw [normalCharacter_apply, bottomCharacter_apply]
    exact ρ.real_values_of_rational hrational _
  obtain ⟨α, hreal, hfield, hunique⟩ := unique_real_extension
    ((normalN φ).subgroupOf (middleL φ)) θ (middleQuotient_odd φ hO) hL hinv hθreal
  have hαρ (n : normalN φ) :
      α.val ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n := by
    have hn := α.property ⟨⟨n.val, normalN_le_middleL φ n.property⟩, n.property⟩
    rw [normalCharacter_apply] at hn
    have he : Subgroup.subgroupOfEquivOfLe (normalN_le_middleL φ)
        ⟨⟨n.val, normalN_le_middleL φ n.property⟩, n.property⟩ = n := Subtype.ext rfl
    simpa only [he] using hn
  refine ⟨α.val, hreal, ?_, hαρ,
    nonempty_prescribed_middle_extension φ ρ X₀ α.val hαρ, ?_⟩
  · simpa only [θ, normalCharacter_field, bottomCharacter_field, hrational] using hfield
  · intro β hβreal hβρ
    exact congrArg Subtype.val (hunique (middleExtensionOfNormalValues φ ρ β hβρ) hβreal)

end Feit.AbelianTwoSemidirectGeometry

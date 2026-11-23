import Feit.SourceAbelianTwoExternalOpening
import Feit.SourceAbelianTwoBlockTransport
import Feit.GlobalAbelianTwoSourceFieldsR2

/-! The source abelian-two detector on the literal external semidirect group
N semidirect (O times P). Rho and its stable block basic sets live on the
original N, and the prescribed real alpha lives on the external N semidirect
O. Its rationality is derived by odd duality. The initial extendibility of rho
constructs the unique real alpha and a nonempty ambient extension fibre.

For every prescribed X in that fibre, the one global-convention source basic
set at an odd prime implies actual unramifiedness. The outside-prime hypotheses
then give Q(X) contained in Q(zeta_(4|P|r)), its conductor divisibility, and
Q(X restricted to N semidirect <t>) contained in Q(zeta_(8r)) for every source
involution t, for that same X. Published realization, Serre and Navarro inputs
remain explicit. No field, conductor, fixed constituent, multiplicity,
extension of a modular class, or inertia conclusion is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceAbelianTwoTheoremR2

open NumberField AbelianTwoSemidirectGeometry

variable {N O P : Type} [Group N] [Group O] [Group P]
  [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
  (φ : O × P →* MulAut N) (ρ : Irr N)
  (α : Irr (N ⋊[oddAction φ] O))
  (X : CharacterExtensions (middleL φ) (middleCharacter φ α))

/-- Forgetting the middle level keeps the literal original upper character. -/
def sameOriginalExtension
    (hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n) :
    CharacterExtensions (normalN φ) (bottomCharacter φ ρ) :=
  CharacterExtensions.towerExtension (normalN φ) (bottomCharacter φ ρ)
    (middleL φ) (normalN_le_middleL φ)
    (middleExtensionOfNormalValues φ ρ (middleCharacter φ α)
      (middleCharacter_normalValues φ ρ α hαρ)) X

@[simp] theorem sameOriginalExtension_val
    (hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n) :
    (sameOriginalExtension φ ρ α X hαρ).val = X.val := rfl

theorem characterField_unramified
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P)
    (hA : BrauerRealisationInput (Ambient φ))
    (hN : BrauerRealisationInput (normalN φ))
    (hL : BrauerRealisationInput (middleL φ))
    (hrational : ρ.field = ⊥)
    (hinv : ∀ e : O × P, ∀ n : N, ρ (φ e n) = ρ n)
    (hαreal : ∀ a : N ⋊[oddAction φ] O, star (α a) = α a)
    (hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓtwo : ℓ ≠ 2)
    (C : GlobalBrauerResidueConvention ℓ)
    (hSerre : C.SerreLatticeIndependenceInput)
    (hNavarro : C.NavarroStableTraceInput (normalN φ))
    (hbasic : C.HasStableBlockBasicSet (twoAction φ) ρ) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  have hmiddle : (middleCharacter φ α).field = ⊥ :=
    middle_rational_of_real φ ρ (middleCharacter φ α) hO hL hrational
      (fun a => by simpa only [middleCharacter_apply] using hαreal ((middleEquiv φ).symm a))
      (middleCharacter_normalValues φ ρ α hαρ)
  obtain ⟨ℬ, U, hℬ, hρ, hU, hbase⟩ := hasStableBlockBasicSet_normal C φ ρ hbasic
  exact GlobalOrdinaryAbelianDetectorR2.characterField_unramified
    (normalN φ) (middleL φ) (normalN_le_middleL φ) (middleCharacter φ α) X
    (twoComplement φ) ℓ C (quotient_isPGroup φ hP) (twoComplement_isPGroup φ hP)
    hA hN hSerre hNavarro hmiddle hℓtwo
    (ComplementQuotientLines.quotient_on_complement_surjective
      (middleL φ) (twoComplement φ) (middleL_complement φ))
    ℬ hℬ (bottomCharacter φ ρ) hρ (bottomCharacter_invariant φ ρ hinv)
    (middleCharacter_normalValues φ ρ α hαρ) U hU hbase

/-- Both source field bounds for every prescribed X. The positive-r result
also applies to the source's odd squarefree r. The restriction characters are
the actual external N semidirect <t> restrictions of this same original X. -/
theorem field_conductor_and_involution_bounds
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P)
    (hA : BrauerRealisationInput (Ambient φ))
    (hN : BrauerRealisationInput (normalN φ))
    (hL : BrauerRealisationInput (middleL φ))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup φ t))
    (hrational : ρ.field = ⊥)
    (hinv : ∀ e : O × P, ∀ n : N, ρ (φ e n) = ρ n)
    (hαreal : ∀ a : N ⋊[oddAction φ] O, star (α a) = α a)
    (hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n)
    (C : ∀ ℓ : ℕ, ℓ.Prime → GlobalBrauerResidueConvention ℓ)
    (hSerre : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).NavarroStableTraceInput (normalN φ))
    {r : ℕ} (hr : 0 < r)
    (hbasic : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ 2 → ¬ ℓ ∣ r →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).HasStableBlockBasicSet (twoAction φ) ρ) :
    X.val.field ≤ cyclotomicField (4 * Nat.card P * r) ∧
      X.val.conductor ∣ 4 * Nat.card P * r ∧
      ∀ t : O × P, orderOf t = 2 →
        (literalInvolutionRestriction φ ρ (sameOriginalExtension φ ρ α X hαρ) t).field ≤
          cyclotomicField (8 * r) := by
  have hmiddle : (middleCharacter φ α).field = ⊥ :=
    middle_rational_of_real φ ρ (middleCharacter φ α) hO hL hrational
      (fun a => by simpa only [middleCharacter_apply] using hαreal ((middleEquiv φ).symm a))
      (middleCharacter_normalValues φ ρ α hαρ)
  have he : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ r →
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
    intro ℓ hℓ hℓtwo hℓr
    let : Fact ℓ.Prime := ⟨hℓ⟩
    exact characterField_unramified φ ρ α X hO hP hA hN hL hrational hinv hαreal hαρ
      ℓ hℓtwo (C ℓ hℓ) (hSerre ℓ hℓ) (hNavarro ℓ hℓ) (hbasic ℓ hℓ hℓtwo hℓr)
  have hupper := AbelianTwoExtensionConductor.field_and_conductor
    (middleL φ) (middleCharacter φ α) X hmiddle hA (quotient_isPGroup φ hP) hr he
  rw [quotient_card] at hupper
  refine ⟨hupper.1, hupper.2, ?_⟩
  intro t ht
  exact literalInvolutionRestriction_field_bound φ ρ
    (sameOriginalExtension φ ρ α X hαρ) hrational t ht (hI t ht) hr he

omit α X in
/-- Full source choice and same-extension conclusion. The assumed
extendibility of rho constructs the unique real alpha; the bounds hold for
every extension X of that alpha, with no replacement of X at any stage. -/
theorem source_exists_and_all_extensions
    (hExtendible : Nonempty (CharacterExtensions (normalN φ) (bottomCharacter φ ρ)))
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P)
    (hA : BrauerRealisationInput (Ambient φ))
    (hN : BrauerRealisationInput (normalN φ))
    (hL : BrauerRealisationInput (middleL φ))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup φ t))
    (hrational : ρ.field = ⊥)
    (hinv : ∀ e : O × P, ∀ n : N, ρ (φ e n) = ρ n)
    (C : ∀ ℓ : ℕ, ℓ.Prime → GlobalBrauerResidueConvention ℓ)
    (hSerre : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).NavarroStableTraceInput (normalN φ))
    {r : ℕ} (hr : 0 < r)
    (hbasic : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ 2 → ¬ ℓ ∣ r →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).HasStableBlockBasicSet (twoAction φ) ρ) :
    ∃ α : Irr (N ⋊[oddAction φ] O),
      (∀ a, star (α a) = α a) ∧
      ∃ hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n,
        Nonempty (CharacterExtensions (middleL φ) (middleCharacter φ α)) ∧
        (∀ β : Irr (N ⋊[oddAction φ] O), (∀ a, star (β a) = β a) →
          (∀ n : N, β (SemidirectProduct.inl n) = ρ n) → β = α) ∧
        ∀ X : CharacterExtensions (middleL φ) (middleCharacter φ α),
          (∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ 2 →
            letI : Fact ℓ.Prime := ⟨hℓ⟩
            (C ℓ hℓ).HasStableBlockBasicSet (twoAction φ) ρ →
              (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) ∧
          X.val.field ≤ cyclotomicField (4 * Nat.card P * r) ∧
          X.val.conductor ∣ 4 * Nat.card P * r ∧
          ∀ t : O × P, orderOf t = 2 →
            (literalInvolutionRestriction φ ρ (sameOriginalExtension φ ρ α X hαρ) t).field ≤
              cyclotomicField (8 * r) := by
  obtain ⟨α, hαreal, hαρ, hext, huniq⟩ :=
    exists_unique_real_external_middle φ ρ hExtendible hO hL hrational
  refine ⟨α, hαreal, hαρ, hext, huniq, ?_⟩
  intro X
  refine ⟨?_, field_conductor_and_involution_bounds φ ρ α X hO hP hA hN hL hI
    hrational hinv hαreal hαρ C hSerre hNavarro hr hbasic⟩
  intro ℓ hℓ hℓtwo
  let : Fact ℓ.Prime := ⟨hℓ⟩
  intro hb
  exact characterField_unramified φ ρ α X hO hP hA hN hL hrational hinv hαreal hαρ
    ℓ hℓtwo (C ℓ hℓ) (hSerre ℓ hℓ) (hNavarro ℓ hℓ) hb

end Feit.SourceAbelianTwoTheoremR2

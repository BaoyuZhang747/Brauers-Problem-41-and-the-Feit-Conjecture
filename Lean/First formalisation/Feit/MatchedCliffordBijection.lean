import Feit.MatchedCliffordExtensions

/-! The actual matched character bijection on the prescribed transported normal characters. -/
noncomputable section

namespace Feit.IrrAbove
variable {G N : Type*} [Group G] [Group N] [Finite N]
  {j : N →* G} {θ η : Irr N}

/-- Changing a proved-equal normal character preserves the actual upper character verbatim. -/
def congrNormal (h : θ = η) : IrrAbove j θ ≃ IrrAbove j η where
  toFun χ := ⟨χ.val, by simpa only [← h] using χ.property⟩
  invFun χ := ⟨χ.val, by simpa only [h] using χ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem congrNormal_val (h : θ = η) (χ : IrrAbove j θ) :
    (congrNormal h χ).val = χ.val := rfl
end Feit.IrrAbove

namespace Feit.MatchedCliffordBijection
open Feit.MatchedPullbackData Feit.MatchedCliffordExtensions Feit.CliffordHom

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c)

local notation "U" => lowerSubgroup P c
local notation "M" => N'.subgroupOf U
local notation "PU" => upperExtension P e c hc
local notation "PL" => lowerExtension P e c hc

theorem upper_normal_character_eq :
    ParameterRealization.normalCharacter (ρ := upperNormal P e c hc) =
      Irr.ofOrdinary (upperCharacter (theta := theta) e) := by
  apply Irr.ext
  intro n
  exact (congrFun (ParameterRealization.normalCharacter_coe (ρ := upperNormal P e c hc)) n).trans
    (congrFun (upperNormal_character P e c hc) n)

theorem lower_normal_character_eq :
    ParameterRealization.normalCharacter (ρ := lowerNormal P e c hc) =
      Irr.ofOrdinary (lowerCharacter P e c hc) := by
  apply Irr.ext
  intro n
  exact (congrFun (ParameterRealization.normalCharacter_coe (ρ := lowerNormal P e c hc)) n).trans
    (congrFun (lowerNormal_character P e c hc) n)

abbrev UpperCharacters := IrrAbove N'.subtype (Irr.ofOrdinary (upperCharacter (theta := theta) e))
abbrev LowerCharacters := IrrAbove (M).subtype (Irr.ofOrdinary (lowerCharacter P e c hc))

/-- Both the group construction and the character correspondence are actual derived objects. -/
def characterEquiv : UpperCharacters (theta := theta) e ≃ LowerCharacters P e c hc :=
  (IrrAbove.congrNormal (upper_normal_character_eq P e c hc)).symm.trans
    ((pairedCharacterEquiv (quotientEquiv P e c hc).symm (factors_compatible P e c hc)).trans
      (IrrAbove.congrNormal (lower_normal_character_eq P e c hc)))

def upperParameterCharacter (B : ParameterRealization PU) : UpperCharacters (theta := theta) e :=
  IrrAbove.congrNormal (upper_normal_character_eq P e c hc) B.toIrrAbove

def lowerParameterCharacter (B : ParameterRealization PU) : LowerCharacters P e c hc :=
  IrrAbove.congrNormal (lower_normal_character_eq P e c hc)
    (B.across (quotientEquiv P e c hc).symm (factors_compatible P e c hc)).toIrrAbove

/-- On every actual parameter the bijection is precisely the same-parameter tensor pairing. -/
theorem characterEquiv_parameter (B : ParameterRealization PU) :
    characterEquiv P e c hc (upperParameterCharacter P e c hc B) =
      lowerParameterCharacter P e c hc B := by
  unfold characterEquiv upperParameterCharacter lowerParameterCharacter
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, pairedCharacterEquiv_parameter]

@[simp] theorem upperParameterCharacter_apply (B : ParameterRealization PU) (v : V) :
    (upperParameterCharacter P e c hc B).val v = B.parameter.tensorRepresentation.character v :=
  B.toIrrAbove_apply v

@[simp] theorem lowerParameterCharacter_apply (B : ParameterRealization PU) (u : U) :
    (lowerParameterCharacter P e c hc B).val u =
      (B.parameter.across (quotientEquiv P e c hc).symm
        (factors_compatible P e c hc)).tensorRepresentation.character u :=
  (B.across (quotientEquiv P e c hc).symm (factors_compatible P e c hc)).toIrrAbove_apply u

/-- Every prescribed upper character occurs, with its constructed common parameter. -/
theorem exists_parameter (χ : UpperCharacters (theta := theta) e) :
    ∃ B : ParameterRealization PU,
      upperParameterCharacter P e c hc B = χ ∧
      characterEquiv P e c hc χ = lowerParameterCharacter P e c hc B := by
  obtain ⟨B, hB⟩ := ParameterRealization.toIrrAbove_surjective (P := PU)
    ((IrrAbove.congrNormal (upper_normal_character_eq P e c hc)).symm χ)
  have heq : upperParameterCharacter P e c hc B = χ := by
    change IrrAbove.congrNormal _ B.toIrrAbove = χ
    rw [hB, Equiv.apply_symm_apply]
  exact ⟨B, heq, heq ▸ characterEquiv_parameter P e c hc B⟩

end Feit.MatchedCliffordBijection

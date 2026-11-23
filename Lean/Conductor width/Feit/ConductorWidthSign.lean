import Feit.ConductorWidthInvolutions
import Feit.ConductorWidthCodeThreshold
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Binary linear forms extend to actual complex characters of the ambient
finite abelian group. The sign character is the literal `(-1)^a` character. -/

noncomputable section
namespace Feit.ConductorWidth

def binarySign : Multiplicative (ZMod 2) →* ℂˣ :=
  (AddChar.zmodChar 2 (ζ := (-1 : ℂˣ)) (by apply Units.ext; norm_num)).toMonoidHom

@[simp]
theorem binarySign_eq_one_iff (a : ZMod 2) :
    binarySign (Multiplicative.ofAdd a) = 1 ↔ a = 0 := by
  change (-1 : ℂˣ) ^ a.val = 1 ↔ a = 0
  fin_cases a
  · change (-1 : ℂˣ) ^ 0 = 1 ↔ (0 : ZMod 2) = 0
    simp
  · change (-1 : ℂˣ) ^ 1 = 1 ↔ (1 : ZMod 2) = 0
    rw [pow_one]
    constructor
    · intro h
      have h' : (-1 : ℂ) = 1 := congrArg Units.val h
      norm_num at h'
    · intro h
      exact (one_ne_zero h).elim

theorem binarySign_ne_one_iff (a : ZMod 2) :
    binarySign (Multiplicative.ofAdd a) ≠ 1 ↔ a ≠ 0 :=
  not_congr (binarySign_eq_one_iff a)

variable {A : Type*} [CommGroup A] [Finite A]

theorem exists_complex_character_of_full_binary_form
    (f : Module.Dual (ZMod 2) (TwoTorsionSpace A)) :
    ∃ η : A →* ℂˣ, ∀ v : TwoTorsionSpace A,
      η (v.toMul : A) = binarySign (Multiplicative.ofAdd (f v)) := by
  obtain ⟨η, hη⟩ := complexDual_extension (twoTorsion A)
    (binarySign.comp f.toAddMonoidHom.toMultiplicativeRight)
  refine ⟨η, fun v => ?_⟩
  exact congrArg (fun q : twoTorsion A →* ℂˣ => q v.toMul) hη

theorem exists_complex_character_of_binary_form
    (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (f : Module.Dual (ZMod 2) U) :
    ∃ η : A →* ℂˣ, ∀ v : U,
      η (v.val.toMul : A) = binarySign (Multiplicative.ofAdd (f v)) := by
  obtain ⟨f', hf'⟩ := f.exists_extend
  obtain ⟨η, hη⟩ := exists_complex_character_of_full_binary_form f'
  refine ⟨η, fun v => ?_⟩
  have heq : f' v.val = f v := congrArg (fun L : U →ₗ[ZMod 2] ZMod 2 => L v) hf'
  rw [hη, heq]

theorem exists_complex_character_detecting_binary_form
    (U : Submodule (ZMod 2) (TwoTorsionSpace A)) (f : Module.Dual (ZMod 2) U) :
    ∃ η : A →* ℂˣ, ∀ v : U, η (v.val.toMul : A) ≠ 1 ↔ f v ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_complex_character_of_binary_form U f
  exact ⟨η, fun v => by rw [hη v, binarySign_ne_one_iff]⟩

end Feit.ConductorWidth

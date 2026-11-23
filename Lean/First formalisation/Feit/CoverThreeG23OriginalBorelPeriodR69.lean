import Feit.CoverThreeG23OriginalBorelInducedR69
import Feit.CoverThreeG23BorelR35
import Mathlib.GroupTheory.Coset.Basic

/-! Values and field of the SAME original Borel induced character.
The orbit sum, finite13 arithmetic and attained value are proved here. The
only new reference parameter is the literal standard-root Gauss evaluation
from ATLAS (1985), Introduction p.xxvii. Actual cover/model and prescribed
central-character assembly remain subsequent original applications. -/

noncomputable section
namespace Feit.CoverThreeG23OriginalBorelPeriodR69

open CoverThreeG23OriginalBorelSquareActionR69
open CoverThreeG23OriginalBorelInertiaR69
open CoverThreeG23OriginalBorelInducedR69
open scoped BigOperators

attribute [local instance] CoverThreeG23OriginalBorelSquareActionR69.prime13

local macro "retainedScalarMap" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInducedR69
    `Feit.CoverThreeG23OriginalBorelInducedR69.scalarMap))
local macro "retainedScalarBijective" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInducedR69
    `Feit.CoverThreeG23OriginalBorelInducedR69.scalarMap_bijective))
local macro "retainedScalarSpec" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInducedR69
    `Feit.CoverThreeG23OriginalBorelInducedR69.actionScalar_spec))

/-- The standard exponential period, without an arbitrary primitive-root choice. -/
def period13 : ℂ :=
  ∑ a ∈ squareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ a.val

private def periodAt (x : F13) : ℂ :=
  ∑ a ∈ squareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val

private def nonsquareMultipliers : Finset F13 := {2, 5, 6, 7, 8, 11}

private theorem square_image : ∀ x : F13, x ∈ squareMultipliers →
    squareMultipliers.image (fun a => a * x) = squareMultipliers := by decide

private theorem nonsquare_image : ∀ x : F13, x ≠ 0 → x ∉ squareMultipliers →
    squareMultipliers.image (fun a => a * x) = nonsquareMultipliers := by decide

private theorem complementary_period :
    (∑ a ∈ nonsquareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ a.val) =
      -1 - period13 := by
  classical
  have hne : FiniteAdditiveCharacterFieldR2.primeCharacter 13 ≠ 1 := by
    intro h
    have he := congrArg (fun f : AddChar F13 ℂ => f 1) h
    have hr : FiniteAdditiveCharacterFieldR2.root 13 = 1 := by
      simpa only [FiniteAdditiveCharacterFieldR2.primeCharacter_one,
        AddChar.one_apply] using he
    exact (FiniteAdditiveCharacterFieldR2.root_primitive 13).ne_one (by decide) hr
  have hsum := AddChar.sum_eq_zero_of_ne_one hne
  have hu : (Finset.univ : Finset F13) =
      insert 0 (squareMultipliers ∪ nonsquareMultipliers) := by decide
  have hzero : (0 : F13) ∉ squareMultipliers ∪ nonsquareMultipliers := by decide
  have hd : Disjoint squareMultipliers nonsquareMultipliers := by decide
  rw [hu, Finset.sum_insert hzero, Finset.sum_union hd] at hsum
  simp only [FiniteAdditiveCharacterFieldR2.primeCharacter_apply,
    ZMod.val_zero, pow_zero] at hsum
  change 1 + (period13 +
    ∑ a ∈ nonsquareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ a.val) = 0 at hsum
  linear_combination hsum

private theorem periodAt_zero : periodAt 0 = 6 := by
  norm_num [periodAt, squareMultipliers_card]

private theorem periodAt_square (x : F13) (hx : x ≠ 0)
    (hs : x ∈ squareMultipliers) : periodAt x = period13 := by
  classical
  have hinj : Set.InjOn (fun a : F13 => a * x) (squareMultipliers : Set F13) :=
    (mul_left_injective₀ hx).injOn
  change (∑ a ∈ squareMultipliers,
    FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val) = period13
  rw [← Finset.sum_image (f := fun a : F13 =>
    FiniteAdditiveCharacterFieldR2.root 13 ^ a.val) hinj, square_image x hs]
  rfl

private theorem periodAt_nonsquare (x : F13) (hx : x ≠ 0)
    (hs : x ∉ squareMultipliers) : periodAt x = -1 - period13 := by
  classical
  have hinj : Set.InjOn (fun a : F13 => a * x) (squareMultipliers : Set F13) :=
    (mul_left_injective₀ hx).injOn
  change (∑ a ∈ squareMultipliers,
    FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val) = -1 - period13
  rw [← Finset.sum_image (f := fun a : F13 =>
    FiniteAdditiveCharacterFieldR2.root 13 ^ a.val) hinj, nonsquare_image x hx hs]
  exact complementary_period

variable {Q : Type} [Group Q]

/-- Vanishing is derived from the actual normal-subgroup induction formula. -/
theorem mu_off_upper (eQ : Q ≃* PSL13) (d : borel eQ)
    (hd : d ∉ upperRange eQ) : (mu eQ).character d = 0 := by
  letI : Fintype (borel eQ) := Fintype.ofFinite _
  rw [mu_character, ← inducedCharacterFunctionOver_complex_eq]
  exact NormalInductionCriterion.induced_off_normal
    (upperRange eQ) (upperCharacter eQ).character d hd

private theorem action_fibre_sum (eQ : Q ≃* PSL13)
    (F : (upperAction eQ).range → ℂ) :
    letI : Fintype (borel eQ) := Fintype.ofFinite _
    letI : Finite (upperAction eQ).range :=
      Finite.of_surjective (upperAction eQ).rangeRestrict
        (MonoidHom.rangeRestrict_surjective (upperAction eQ))
    letI : Fintype (upperAction eQ).range := Fintype.ofFinite _
    (∑ d : borel eQ, F ((upperAction eQ).rangeRestrict d)) =
      13 * ∑ r : (upperAction eQ).range, F r := by
  classical
  letI : Fintype (borel eQ) := Fintype.ofFinite _
  letI : Finite (upperAction eQ).range :=
    Finite.of_surjective (upperAction eQ).rangeRestrict
      (MonoidHom.rangeRestrict_surjective (upperAction eQ))
  letI : Fintype (upperAction eQ).range := Fintype.ofFinite _
  let A := (upperAction eQ).rangeRestrict
  have hA : Function.Surjective A := MonoidHom.rangeRestrict_surjective _
  have hk : A.ker = upperRange eQ :=
    (MonoidHom.ker_rangeRestrict (upperAction eQ)).trans (upperAction_ker eQ)
  have hc (r : (upperAction eQ).range) : Nat.card {d : borel eQ // A d = r} = 13 := by
    calc
      Nat.card {d : borel eQ // A d = r} = Nat.card A.ker :=
        Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hA r)
      _ = Nat.card (upperRange eQ) := by rw [hk]
      _ = 13 := upper_card eQ
  change (∑ d : borel eQ, F (A d)) = _
  rw [← Fintype.sum_fiberwise' A F]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hc]
  exact (Finset.mul_sum _ _ _).symm

/-- The six-square value formula for the stored mu and literal unipotent. -/
theorem mu_upper_value (eQ : Q ≃* PSL13) (x : F13) :
    (mu eQ).character (unipotent eQ (Multiplicative.ofAdd x)) =
      ∑ a ∈ squareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val := by
  classical
  letI : Fintype (borel eQ) := Fintype.ofFinite _
  letI : Finite (upperAction eQ).range :=
    Finite.of_surjective (upperAction eQ).rangeRestrict
      (MonoidHom.rangeRestrict_surjective (upperAction eQ))
  letI : Fintype (upperAction eQ).range := Fintype.ofFinite _
  let u := upperEquiv eQ (Multiplicative.ofAdd x)
  let F : (upperAction eQ).range → ℂ :=
    fun r => (upperCharacter eQ).character ((r : MulAut (upperRange eQ)) u)
  have hinv (d : borel eQ) :
      NormalInductionCriterion.normalConjugation (upperRange eQ) d u =
        upperAction eQ d⁻¹ u := by
    apply Subtype.ext
    change d⁻¹ * (u : borel eQ) * d = d⁻¹ * (u : borel eQ) * (d⁻¹)⁻¹
    rw [inv_inv]
  have hreverse :
      (∑ d : borel eQ, (upperCharacter eQ).character
        (NormalInductionCriterion.normalConjugation (upperRange eQ) d u)) =
        ∑ d : borel eQ, F ((upperAction eQ).rangeRestrict d) := by
    refine Fintype.sum_equiv (Equiv.inv (borel eQ)) _ _ ?_
    intro d
    rw [hinv]
    rfl
  have hscalar : (∑ r : (upperAction eQ).range, F r) =
      ∑ a : {a : F13 // a ∈ squareMultipliers},
        FiniteAdditiveCharacterFieldR2.root 13 ^ (a.val * x).val := by
    refine Fintype.sum_bijective (retainedScalarMap eQ)
      (retainedScalarBijective eQ) F _ ?_
    intro r
    dsimp only [F, u]
    rw [(retainedScalarSpec eQ r).2, upperCharacter_value]
    rfl
  have hfinite : (∑ r : (upperAction eQ).range, F r) =
      ∑ a ∈ squareMultipliers,
        FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val :=
    hscalar.trans (Finset.sum_subtype squareMultipliers (fun _ => Iff.rfl)
      (fun a : F13 => FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val)).symm
  change (mu eQ).character (u : borel eQ) = _
  rw [mu_character, ← inducedCharacterFunctionOver_complex_eq,
    NormalInductionCriterion.induced_restriction, upper_card, hreverse,
    action_fibre_sum, hfinite]
  ring

theorem mu_values (eQ : Q ≃* PSL13) (d : borel eQ) :
    (mu eQ).character d = 6 ∨ (mu eQ).character d = 0 ∨
      (mu eQ).character d = period13 ∨ (mu eQ).character d = -1 - period13 := by
  classical
  by_cases hd : d ∈ upperRange eQ
  · obtain ⟨x, rfl⟩ := hd
    change (mu eQ).character (unipotent eQ (Multiplicative.ofAdd x.toAdd)) = 6 ∨
      (mu eQ).character (unipotent eQ (Multiplicative.ofAdd x.toAdd)) = 0 ∨
      (mu eQ).character (unipotent eQ (Multiplicative.ofAdd x.toAdd)) = period13 ∨
      (mu eQ).character (unipotent eQ (Multiplicative.ofAdd x.toAdd)) = -1 - period13
    simp only [mu_upper_value]
    change periodAt x.toAdd = 6 ∨ periodAt x.toAdd = 0 ∨
      periodAt x.toAdd = period13 ∨ periodAt x.toAdd = -1 - period13
    by_cases hx : x.toAdd = 0
    · exact Or.inl (by simpa only [hx] using periodAt_zero)
    · by_cases hs : x.toAdd ∈ squareMultipliers
      · exact Or.inr (Or.inr (Or.inl (periodAt_square x.toAdd hx hs)))
      · exact Or.inr (Or.inr (Or.inr (periodAt_nonsquare x.toAdd hx hs)))
  · exact Or.inr (Or.inl (mu_off_upper eQ d hd))

theorem mu_period_attained (eQ : Q ≃* PSL13) :
    (mu eQ).character (unipotent eQ (Multiplicative.ofAdd 1)) = period13 := by
  rw [mu_upper_value]
  simp only [mul_one, period13]

private theorem root_pow_mod (n : ℕ) :
    FiniteAdditiveCharacterFieldR2.root 13 ^ n =
      FiniteAdditiveCharacterFieldR2.root 13 ^ (n % 13) :=
  pow_eq_pow_of_modEq (show Nat.ModEq 13 n (n % 13) by simp [Nat.ModEq])
    (FiniteAdditiveCharacterFieldR2.root_primitive 13).pow_eq_one

/-- The finite multiplicity bridge to the literal published Gauss sum. -/
theorem square_sum_eq_twice_period :
    (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) =
      2 * period13 := by
  have hi : Finset.Icc 1 12 = ({1,2,3,4,5,6,7,8,9,10,11,12} : Finset ℕ) := by decide
  calc
    (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) =
        ∑ i ∈ Finset.Icc 1 12,
          FiniteAdditiveCharacterFieldR2.root 13 ^ ((i ^ 2) % 13) :=
      Finset.sum_congr rfl (fun i _ => root_pow_mod (i ^ 2))
    _ = 2 * period13 := by
      have h1 : (1 : F13) ∉ ({3,4,9,10,12} : Finset F13) := by decide
      have h3 : (3 : F13) ∉ ({4,9,10,12} : Finset F13) := by decide
      have h4 : (4 : F13) ∉ ({9,10,12} : Finset F13) := by decide
      have h9 : (9 : F13) ∉ ({10,12} : Finset F13) := by decide
      have h10 : (10 : F13) ∉ ({12} : Finset F13) := by decide
      rw [hi]
      simp only [period13, squareMultipliers, Finset.sum_insert h1,
        Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_insert h9,
        Finset.sum_insert h10, Finset.sum_singleton]
      norm_num [ZMod.val_ofNat, ZMod.val_one_eq_one_mod]
      ring

/-- Only the raw standard-root scalar identity is an external reference input. -/
theorem period13_gauss
    (hGauss13 : (1 / 2 : ℂ) *
      (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) =
        ((Real.sqrt 13 : ℂ) - 1) / 2) :
    2 * period13 + 1 = (Real.sqrt 13 : ℂ) := by
  rw [square_sum_eq_twice_period] at hGauss13
  linear_combination 2 * hGauss13

/-- Exact field attainment for the SAME stored induced character. -/
theorem mu_field (eQ : Q ≃* PSL13)
    (hGauss13 : (1 / 2 : ℂ) *
      (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) =
        ((Real.sqrt 13 : ℂ) - 1) / 2) :
    (mu eQ).field = IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)} :=
  CoverThreeG23BorelR35.period_value_field (mu eQ) period13 (Real.sqrt 13 : ℂ)
    (period13_gauss hGauss13) (mu_values eQ)
    ⟨unipotent eQ (Multiplicative.ofAdd 1), mu_period_attained eQ⟩

end Feit.CoverThreeG23OriginalBorelPeriodR69

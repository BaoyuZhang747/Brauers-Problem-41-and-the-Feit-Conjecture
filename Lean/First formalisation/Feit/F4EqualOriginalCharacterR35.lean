import Feit.F4EqualIsolatedArithmeticR34
import Feit.F4IsolatedJordanAdapterR34
import Feit.CyclicAutomorphismCharacters

/-! Rationality and full ambient invariance for the original equal labels.
The source supplies the same canonical Jordan characters, geometric inverter,
centralizer Lang map and exceptional factor swap. Both degree injectivity and
the two character conditions are deductions, including the unitary q=2 case.
The final character is literally the normalCharacter used by cyclic joining. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualOriginalCharacterR35
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2IsolatedJordanAdapterR30 G2SplitJordanRationalityR31
open F4EqualIsolatedArithmeticR34 F4IsolatedJordanAdapterR34
open CyclicAutomorphismAmbient

private theorem ordered_pair_injective (degree : Fin 3 → ℕ)
    (hdiagonal : ∀ i j t, degree i * degree j = degree t * degree t →
      i = t ∧ j = t) :
    Function.Injective (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2)) := by
  have hinjective : Function.Injective degree := by
    intro i j hij
    exact (hdiagonal i j i (congrArg (fun x => degree i * x) hij.symm)).2.symm
  intro a b hab
  exact Prod.ext (hinjective (congrArg Prod.fst hab))
    (hinjective (congrArg Prod.snd hab))

private theorem normal_data_of_diagonal
    {S D : Type*} [Group S] [Finite S] [Group D]
    (F : MulAut D) (s : fixedSubgroup F) (hs : orderOf s = 3)
    (phi gamma : MulAut S) (degree : Fin 3 → ℕ)
    (hdiagonal : ∀ i j t, degree i * degree j = degree t * degree t →
      i = t ∧ j = t)
    (J : JordanSource s phi 3 (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2)))
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hswap : ∀ a b : Fin 3, ∀ g : S,
      J.character s (b, a) (gamma g) = J.character s (a, b) g)
    (i : Fin 3) :
    (normalCharacter gamma (J.character s (i, i))).field = ⊥ ∧
      ∀ a : Ambient gamma, ∀ n : normal gamma,
        normalCharacter gamma (J.character s (i, i))
          (conjugationAction (normal gamma) a n) =
        normalCharacter gamma (J.character s (i, i)) n := by
  obtain ⟨v, hv⟩ := exists_rational_inverter F s w hw hLang
  have hrational : (J.character s (i, i)).field ≤ ⊥ :=
    field_le_bot s 3 (Or.inl rfl) hs phi
      (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2))
      (ordered_pair_injective degree hdiagonal) J v hv (i, i)
  refine ⟨(normalCharacter_field gamma _).trans (le_antisymm hrational bot_le), ?_⟩
  exact normalCharacter_invariant gamma (J.character s (i, i)) (hswap i i)

/-- The original split equal-label character is rational and fully invariant. -/
theorem split_normal_data
    {S D : Type*} [Group S] [Finite S] [Group D]
    (q : ℕ) (hq : 2 ≤ q)
    (F : MulAut D) (s : fixedSubgroup F) (hs : orderOf s = 3)
    (phi gamma : MulAut S)
    (J : JordanSource s phi 3
      (fun p : Fin 3 × Fin 3 => (splitDegree q p.1, splitDegree q p.2)))
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hswap : ∀ a b : Fin 3, ∀ g : S,
      J.character s (b, a) (gamma g) = J.character s (a, b) g)
    (i : Fin 3) :
    (normalCharacter gamma (J.character s (i, i))).field = ⊥ ∧
      ∀ a : Ambient gamma, ∀ n : normal gamma,
        normalCharacter gamma (J.character s (i, i))
          (conjugationAction (normal gamma) a n) =
        normalCharacter gamma (J.character s (i, i)) n := by
  exact normal_data_of_diagonal F s hs phi gamma (splitDegree q)
    (split_diagonal_degree_unique q hq) J w hw hLang hswap i

/-- The original unitary equal-label character, also at q=2, has both properties. -/
theorem unitary_normal_data
    {S D : Type*} [Group S] [Finite S] [Group D]
    (q : ℕ) (hq : 2 ≤ q)
    (F : MulAut D) (s : fixedSubgroup F) (hs : orderOf s = 3)
    (phi gamma : MulAut S)
    (J : JordanSource s phi 3
      (fun p : Fin 3 × Fin 3 => (unitaryDegree q p.1, unitaryDegree q p.2)))
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hswap : ∀ a b : Fin 3, ∀ g : S,
      J.character s (b, a) (gamma g) = J.character s (a, b) g)
    (i : Fin 3) :
    (normalCharacter gamma (J.character s (i, i))).field = ⊥ ∧
      ∀ a : Ambient gamma, ∀ n : normal gamma,
        normalCharacter gamma (J.character s (i, i))
          (conjugationAction (normal gamma) a n) =
        normalCharacter gamma (J.character s (i, i)) n := by
  exact normal_data_of_diagonal F s hs phi gamma (unitaryDegree q)
    (unitary_diagonal_degree_unique q hq) J w hw hLang hswap i

end Feit.F4EqualOriginalCharacterR35

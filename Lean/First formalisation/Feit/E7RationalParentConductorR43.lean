import Feit.RationalExtensionTowerR11
import Feit.SourceCyclicConductorR2

/-!
# The same rational-parent extension in the odd-E7 conductor step

`e7_pairs.tex`, rational-parent construction: odd-middle uniqueness selects
one ambient extension; its actual restriction to the middle is rational, and
the source conductor theorem bounds that SAME extension. No middle extension,
ambient extension, upper field or ramification conclusion is an input.
Actual ordinary/block basic sets and their precise published reduction inputs
remain explicit. Diagonal matching and the E7 source specialization are separate.
-/

noncomputable section
namespace Feit.E7RationalParentConductorR43
open NumberField CyclicSemidirectDetectorGeometry CharacterExtensions
  SourceCyclicConductorR2

variable {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (phi : A)
  (hsplit : N.IsComplement' (Subgroup.zpowers phi))

include hsplit in
/-- The literal odd-middle quotient has the original odd order factor. -/
theorem middle_quotient_card (a m : ℕ) (ho : orderOf phi = 2 ^ a * m)
    (hm : Odd m) :
    Nat.card (overgroup N phi (2 ^ a) ⧸ N.subgroupOf (overgroup N phi (2 ^ a))) = m := by
  let B := overgroup N phi (2 ^ a)
  letI := overgroup_normal N phi hsplit (2 ^ a)
  have hb : Nat.card (A ⧸ B) = 2 ^ a :=
    SourceCyclicDetectorGroups.quotient_card N phi hsplit ho
      (SourceCyclicIntegralDetector.dyadic_coprime hm)
  have hn : Nat.card (A ⧸ N) = orderOf phi := by
    rw [← Nat.card_congr (ComplementQuotientLines.quotientEquiv N
      (Subgroup.zpowers phi) hsplit).toEquiv, Nat.card_zpowers]
  have h := N.relIndex_mul_index (show N ≤ B from le_sup_left)
  change Nat.card (B ⧸ N.subgroupOf B) * Nat.card (A ⧸ B) = Nat.card (A ⧸ N) at h
  rw [hb, hn, ho] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ a)
  simpa only [Nat.mul_comm] using h

include hsplit in
/-- Actual odd-middle uniqueness and the source detector construct one X
with both required properties. All source data precedes the choice of X. -/
theorem exists_same_extension (a m : ℕ) (ho : orderOf phi = 2 ^ a * m)
    (hm : Odd m) (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hB : BrauerRealisationInput (overgroup N phi (2 ^ a)))
    (rho : Irr N) (hrational : rho.field = ⊥)
    (hinv : ∀ g : A, ∀ n : N, rho (MulAut.conjNormal g n) = rho n)
    (r : ℕ) (hr : 0 < r)
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt N (complement phi m) rho ell (C ell hell))) :
    ∃ X : CharacterExtensions N rho,
      (∀ b : overgroup N phi (2 ^ a), X (b : A) ∈ (⊥ : IntermediateField ℚ ℂ)) ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
      X.val.conductor ∣ 8 * 2 ^ a * r := by
  let B := overgroup N phi (2 ^ a)
  letI := overgroup_normal N phi hsplit (2 ^ a)
  letI : IsCyclic (B ⧸ N.subgroupOf B) := overgroup_quotient_cyclic N phi hsplit _
  have hcomp : B.IsComplement' (complement phi m) :=
    SourceCyclicDetectorGroups.overgroup_complement N phi hsplit ho
      (SourceCyclicIntegralDetector.dyadic_coprime hm)
  letI : IsCyclic (complement phi m) :=
    inferInstanceAs (IsCyclic (Subgroup.zpowers (phi ^ m)))
  letI : IsCyclic (A ⧸ B) := isCyclic_of_surjective
    (ComplementQuotientLines.quotientEquiv B (complement phi m) hcomp).toMonoidHom
    (ComplementQuotientLines.quotientEquiv B (complement phi m) hcomp).surjective
  have hodd : Odd (Nat.card (B ⧸ N.subgroupOf B)) := by
    rw [middle_quotient_card N phi hsplit a m ho hm]
    exact hm
  obtain ⟨X, hX⟩ := RationalExtensionTowerR11.exists_extension_rational_on_middle
    N rho B le_sup_left hodd hB hrational hinv
  let alpha := (restriction N rho B le_sup_left X).val
  have halpha (b : B) : alpha b = X (b : A) :=
    restriction_apply N rho B le_sup_left X b
  have hfield : alpha.field = rho.field := by
    rw [hrational]
    apply le_antisymm _ bot_le
    apply characterField_le_iff.mpr
    intro b
    rw [halpha b]
    exact hX b
  have hext (n : N) : alpha ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = rho n := by
    rw [halpha]
    exact X.property n
  let Y : CharacterExtensions B alpha := ⟨X.val, fun b => (halpha b).symm⟩
  have hquadratic : Module.finrank ℚ rho.field ≤ 2 := by
    rw [hrational, IntermediateField.finrank_bot]
    decide
  have hbase (ell : ℕ) (hell : ell.Prime) (_h2 : ell ≠ 2) (_hr : ¬ ell ∣ r) :
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 rho.field) = 1 := by
    letI : Fact ell.Prime := ⟨hell⟩
    apply CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
      1 ell hell.not_dvd_one rho.field
    rw [hrational]
    exact bot_le
  have hbound := quadratic_field_and_conductor N phi hsplit a m ho hm hA hN rho hinv
    hquadratic r hr hbase C hpublished hsets alpha hext hfield Y
  exact ⟨X, hX, hbound⟩

end Feit.E7RationalParentConductorR43

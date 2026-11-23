import Feit.E7OrderThreeOriginalSeriesR43
import Feit.E7RationalParentConductorR43
import Feit.E7RationalParentInvarianceR43

/-!
# Every original order-three character has the same bounded parent extension

The actual index-two restrictions and isotypy exhaust the 33 characters on
the cover. For each one, construct one extension on the adjoint-by-field
ambient group, with the prescribed inflated trace, rational middle restriction
and conductor bound. The rationality and field-fixation families are the
intermediate conclusions of the original Jordan argument, not extra cited
background. The exact source basic sets still require E7 instantiation.
No full-actor matched pair, diagonal lower field or whole E7 closure is claimed.
-/

noncomputable section
namespace Feit.E7OrderThreeParentExtensionsR43
open NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  PartitionJordanStringsR3

variable {A N : Type} [Group A] [Finite A] [Group N] [Finite N]
  (D : Subgroup A) [D.Normal] (phi : A)
  (hsplit : D.IsComplement' (Subgroup.zpowers phi))
  (S : Subgroup D) [S.Normal] (ED EZ : Set (Irr D))
  (epsilon : D ⧸ S →* ℂˣ) (hindex : Nat.card (D ⧸ S) = 2)
  (hne : epsilon ≠ 1) (hdisjoint : Disjoint ED EZ)
  (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)

include hsplit hindex hne hdisjoint htwist in
theorem all33_parent_extensions
    (pi : N →* S) (hpi : Function.Surjective pi) (Z : Subgroup N) (hker : pi.ker = Z)
    (EN : Set (Irr N))
    (labelsD : (PartitionOf 6 × PartitionOf 3) ≃ ED)
    (labelsN : (PartitionOf 6 × PartitionOf 3) ≃ EN)
    (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr N,
      Irr.LiesAbove (S.subtype.comp pi) theta chi → theta ∈ EN)
    (hrational : ∀ chi : ED, chi.val.field = ⊥)
    (hfield : ∀ chi : ED, ∀ d : D, chi.val (MulAut.conjNormal phi d) = chi.val d)
    (a m : ℕ) (ho : orderOf phi = 2 ^ a * m) (hm : Odd m)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hB : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (r : ℕ) (hr : 0 < r)
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput D)
    (hsets : ∀ chi : ED, ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt D (complement phi m) chi.val ell (C ell hell))) :
    Nat.card EN = 33 ∧
      ∀ theta : EN, ∃ X : Irr A,
        (∀ n : N, X (D.subtype (S.subtype (pi n))) = theta.val n) ∧
        (∀ b : overgroup D phi (2 ^ a), X (b : A) ∈ (⊥ : IntermediateField ℚ ℂ)) ∧
        X.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
        X.conductor ∣ 8 * 2 ^ a * r := by
  obtain ⟨hcard, lift, htrace, _hcentral⟩ :=
    E7OrderThreeOriginalSeriesR43.original_all33 S ED EZ epsilon hindex hne hdisjoint
      htwist pi hpi Z hker EN labelsD labelsN hSFTV
  refine ⟨hcard, ?_⟩
  intro theta
  obtain ⟨chi, rfl⟩ := lift.surjective theta
  obtain ⟨rho, hrho, hlift⟩ := htrace chi
  have hinv := E7RationalParentInvarianceR43.ambient_fixed D phi hsplit chi.val (hfield chi)
  obtain ⟨X, hmiddle, hbound, hconductor⟩ :=
    E7RationalParentConductorR43.exists_same_extension D phi hsplit a m ho hm hA hD hB
      chi.val (hrational chi) hinv r hr C hpublished (hsets chi)
  refine ⟨X.val, ?_, hmiddle, hbound, hconductor⟩
  intro n
  calc
    X.val (D.subtype (S.subtype (pi n))) = chi.val (S.subtype (pi n)) :=
      X.property (S.subtype (pi n))
    _ = rho.character (pi n) := (congrFun hrho (pi n)).symm
    _ = (lift chi).val n := (congrArg (fun psi : Irr N => psi n) hlift).symm

end Feit.E7OrderThreeParentExtensionsR43

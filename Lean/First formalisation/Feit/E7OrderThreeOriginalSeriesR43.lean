import Feit.E7OddConnectedInvolutionSeriesR39

/-!
# The original odd-E7 order-three series: restriction, inflation and exhaustion

Current `e7_order_three.tex`, the index-two restriction/isotypy argument
(A9/A10 in the reviewed original application). The retained index-two
restriction theorems are used for the actual adjoint series and its disjoint
order-six central twist. The full type-A Jordan label bijections and only
constituent membership for the original isotypy are precise cited inputs.
Irreducibility, distinctness, exhaustive inflation and central triviality
are deductions, not inputs. This does not assert rationality, field fixation,
the rational-parent construction or the full-actor matched-pair conclusion.
-/

noncomputable section
namespace Feit.E7OrderThreeOriginalSeriesR43

open E7OddConnectedInvolutionSeriesR39 E7IsolatedPartitionCensusR36
  PartitionJordanStringsR3

variable {D N : Type} [Group D] [Group N] [Finite D] [Finite N]
  (S : Subgroup D) [S.Normal]
  (ED EZ : Set (Irr D)) (epsilon : D ⧸ S →* ℂˣ)
  (hindex : Nat.card (D ⧸ S) = 2) (hne : epsilon ≠ 1)
  (hdisjoint : Disjoint ED EZ)
  (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)

private theorem self_pairing_ne_zero (theta : Irr N) :
    characterInnerProduct (theta : N → ℂ) (theta : N → ℂ) ≠ 0 := by
  letI : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible
  rw [← theta.realization_character]
  change characterInnerProduct (Representation.character theta.realization.representation)
    (Representation.character theta.realization.representation) ≠ 0
  rw [characterInnerProduct_eq_finrank,
    Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  exact one_ne_zero

include hindex hne hdisjoint htwist in
/-- All33 target characters are the same distinct inflations of the original
index-two restrictions. The central kernel acts trivially on every one. -/
theorem original_all33 (pi : N →* S) (hpi : Function.Surjective pi)
    (Z : Subgroup N) (hker : pi.ker = Z) (EN : Set (Irr N))
    (labelsD : (PartitionOf 6 × PartitionOf 3) ≃ ED)
    (labelsN : (PartitionOf 6 × PartitionOf 3) ≃ EN)
    (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr N,
      Irr.LiesAbove (S.subtype.comp pi) theta chi → theta ∈ EN) :
    Nat.card EN = 33 ∧
      ∃ lift : ED ≃ EN,
        (∀ chi : ED, ∃ rho : OrdinaryIrreducibleCharacter S,
          rho.character = (chi.val : D → ℂ) ∘ S.subtype ∧
          (lift chi).val = Irr.ofOrdinary (rho.pullback pi hpi)) ∧
        ∀ theta : EN, ∀ z : N, z ∈ Z → theta.val z = theta.val 1 := by
  classical
  have hd : Nat.card ED = 33 := series_card ED labelsD
  have hn : Nat.card EN = 33 := series_card EN labelsN
  letI : Finite ED := Nat.finite_of_card_ne_zero (by rw [hd]; decide)
  letI : Finite EN := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  letI : Fintype ED := Fintype.ofFinite ED
  letI : Fintype EN := Fintype.ofFinite EN
  have hex (chi : ED) :=
    actual_restriction S ED EZ epsilon hindex hne hdisjoint htwist chi.property
  let rho (chi : ED) : OrdinaryIrreducibleCharacter S := (hex chi).choose
  have hrho (chi : ED) : (rho chi).character = (chi.val : D → ℂ) ∘ S.subtype :=
    (hex chi).choose_spec
  let inflated (chi : ED) : Irr N := Irr.ofOrdinary ((rho chi).pullback pi hpi)
  have hvalue (chi : ED) : (inflated chi : N → ℂ) =
      (chi.val : D → ℂ) ∘ (S.subtype.comp pi) := by
    funext n
    change (rho chi).character (pi n) = chi.val (S.subtype (pi n))
    exact congrFun (hrho chi) (pi n)
  have hmember (chi : ED) : inflated chi ∈ EN := by
    apply hSFTV chi.val chi.property (inflated chi)
    unfold Irr.LiesAbove
    rw [← hvalue chi]
    exact self_pairing_ne_zero (inflated chi)
  let lift (chi : ED) : EN := ⟨inflated chi, hmember chi⟩
  have hinj : Function.Injective lift := by
    intro chi psi he
    apply Subtype.ext
    apply restriction_injective S ED EZ epsilon hindex hne hdisjoint htwist chi.property psi.property
    funext s
    obtain ⟨n, hnpi⟩ := hpi s
    have hv := congrArg (fun theta : EN => theta.val n) he
    change inflated chi n = inflated psi n at hv
    rw [congrFun (hvalue chi) n, congrFun (hvalue psi) n] at hv
    simpa only [Function.comp_apply, MonoidHom.comp_apply, hnpi] using hv
  have hbij : Function.Bijective lift :=
    (Fintype.bijective_iff_injective_and_card lift).mpr
      ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hd.trans hn.symm⟩
  refine ⟨hn, Equiv.ofBijective lift hbij, ?_, ?_⟩
  · intro chi
    exact ⟨rho chi, hrho chi, rfl⟩
  · intro theta z hz
    obtain ⟨chi, rfl⟩ := hbij.surjective theta
    have hpiz : pi z = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact hz)
    change inflated chi z = inflated chi 1
    rw [congrFun (hvalue chi) z, congrFun (hvalue chi) 1]
    simp only [Function.comp_apply, MonoidHom.comp_apply, hpiz, map_one]

end Feit.E7OrderThreeOriginalSeriesR43

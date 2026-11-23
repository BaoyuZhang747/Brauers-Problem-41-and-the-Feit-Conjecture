import Feit.G2OriginalKFixedMatchedR29
import Feit.G2PlusOddExceptionalInputR29
import Feit.OddDualityTheorem

/-! The odd-f branch of the original G2[1] conclusion. The quotient
factors, rational odd extension and same-K fixed upper character are
deductions. Only the precise local exceptional-involution input is used;
original rationality and invariance remain independent cited facts. -/
noncomputable section
namespace Feit.G2PlusOriginalOddConclusionR29
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient CharacterExtensions

set_option Elab.async false

variable {X : Type*} [Group X] (sigma : X →* X)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
local notation "S" => fixed sigma (2 * f)
local notation "N" => normal phi
local notation "E2" => Subgroup.zpowers ((generator phi) ^ f)
local notation "Eodd" => Subgroup.zpowers ((generator phi) ^ 2)

include A in
/-- The displayed involution and odd field factors are actual complements,
including the trivial odd factor when f=1. -/
theorem quotient_factors (hodd : Odd f) :
    Nat.card E2 = 2 ∧ Nat.card Eodd = f ∧ (E2).IsComplement' Eodd := by
  letI : CommGroup ((Ambient phi) ⧸ N) := IsCyclic.commGroup
  have hg : orderOf (generator phi) = 2 * f := (generator_order phi).trans A.order
  have hc2 : Nat.card E2 = 2 := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hf.ne' (by rw [hg]; exact dvd_mul_left f 2), hg]
    exact Nat.mul_div_left 2 hf
  have hco : Nat.card Eodd = f := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (by decide : 2 ≠ 0)
      (by rw [hg]; exact dvd_mul_right 2 f), hg]
    exact Nat.mul_div_cancel_left f (by decide)
  refine ⟨hc2, hco, Subgroup.isComplement'_of_coprime ?_ ?_⟩
  · rw [hc2, hco, quotient_card, A.order]
  · rw [hc2, hco]
    exact Nat.coprime_two_left.mpr hodd

/-- The SAME selected square root of -3 belongs to the lower cubic field. -/
theorem negativeThree_field_le :
    IntermediateField.adjoin ℚ {G2PrincipalParityResponseR28.negativeThreeRoot} ≤
      cyclotomicField 3 := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  have hzeta : (G2FixedSixCharacterR26.zeta3 : ℂ) ∈ cyclotomicField 3 :=
    mem_cyclotomicField_of_pow_eq_one G2FixedSixCharacterR26.zeta3_primitive.pow_eq_one
  exact add_mem (mul_mem (natCast_mem _ 2) hzeta) (one_mem _)

private theorem normalCharacter_invariant_on_subgroup
    {G : Type*} [Group G] [Finite G] (N0 B0 : Subgroup G) [N0.Normal]
    (hNB : N0 ≤ B0) (theta0 : Irr N0)
    (hi : ∀ a : G, ∀ n : N0, theta0 (conjugationAction N0 a n) = theta0 n) :
    ∀ a : B0, ∀ n : N0.subgroupOf B0,
      CharacterExtensions.normalCharacter N0 theta0 B0 hNB
          (conjugationAction (N0.subgroupOf B0) a n) =
        CharacterExtensions.normalCharacter N0 theta0 B0 hNB n := by
  intro a n
  calc
    CharacterExtensions.normalCharacter N0 theta0 B0 hNB
        (conjugationAction (N0.subgroupOf B0) a n) =
        theta0 (Subgroup.subgroupOfEquivOfLe hNB
          (conjugationAction (N0.subgroupOf B0) a n)) :=
      CharacterExtensions.normalCharacter_apply N0 theta0 B0 hNB _
    _ = theta0 (conjugationAction N0 (a : G)
        (Subgroup.subgroupOfEquivOfLe hNB n)) := rfl
    _ = theta0 (Subgroup.subgroupOfEquivOfLe hNB n) :=
      hi (a : G) (Subgroup.subgroupOfEquivOfLe hNB n)
    _ = CharacterExtensions.normalCharacter N0 theta0 B0 hNB n :=
      (CharacterExtensions.normalCharacter_apply N0 theta0 B0 hNB n).symm

private theorem rational_odd_extension
    {G0 : Type*} [Group G0] [Finite G0] (N0 B0 : Subgroup G0) [N0.Normal]
    (hNB : N0 ≤ B0) (theta0 : Irr N0)
    [IsCyclic (B0 ⧸ N0.subgroupOf B0)]
    (hodd0 : Odd (Nat.card (B0 ⧸ N0.subgroupOf B0)))
    (hB0 : BrauerRealisationInput B0) (hfield0 : theta0.field = ⊥)
    (hi0 : ∀ a : G0, ∀ n : N0, theta0 (conjugationAction N0 a n) = theta0 n) :
    ∃ X0 : CharacterExtensions (N0.subgroupOf B0)
      (CharacterExtensions.normalCharacter N0 theta0 B0 hNB), X0.val.field = ⊥ := by
  let theta1 := CharacterExtensions.normalCharacter N0 theta0 B0 hNB
  have hf1 : theta1.field = ⊥ :=
    (CharacterExtensions.normalCharacter_field N0 theta0 B0 hNB).trans hfield0
  have hi1 := normalCharacter_invariant_on_subgroup N0 B0 hNB theta0 hi0
  have hreal1 : ∀ n : N0.subgroupOf B0, star (theta1 n) = theta1 n := by
    intro n
    have hn : theta1 n ∈ (⊥ : IntermediateField ℚ ℂ) := hf1 ▸ mem_characterField theta1 n
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hn
    rw [← hr]
    simp
  obtain ⟨X0, _, hX0, _⟩ :=
    unique_real_extension (N0.subgroupOf B0) theta1 hodd0 hB0 hi1 hreal1
  exact ⟨X0, hX0.trans hf1⟩

private theorem joined_rational_odd_extension
    {G0 : Type*} [Group G0] [Finite G0] (N0 : Subgroup G0) [N0.Normal]
    [IsCyclic (G0 ⧸ N0)] (theta0 : Irr N0)
    (E20 Eodd0 : Subgroup (G0 ⧸ N0)) (hcomp0 : E20.IsComplement' Eodd0)
    (hodd0 : Odd (Nat.card Eodd0)) (hfield0 : theta0.field = ⊥)
    (hi0 : ∀ a : G0, ∀ n : N0, theta0 (conjugationAction N0 a n) = theta0 n)
    (hB0 : BrauerRealisationInput G0)
    (hBo0 : BrauerRealisationInput (quotientPreimage N0 Eodd0))
    (Ksmall Kcommon : IntermediateField ℚ ℂ) (hK0 : Ksmall ≤ Kcommon)
    (hX20 : ∃ X20 : OnPreimage N0 theta0 E20, X20.val.field ≤ Ksmall) :
    ∃ Z0 : CharacterExtensions N0 theta0,
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure Kcommon tau →
          Irr.galoisConjugate hB0 tau Z0.val = Z0.val := by
  obtain ⟨X20, hX20⟩ := hX20
  let B0 := quotientPreimage N0 Eodd0
  let NB0 := Subgroup.subgroupOf N0 B0
  let e0 := preimageQuotientEquiv N0 Eodd0
  letI : IsCyclic (B0 ⧸ NB0) := isCyclic_of_surjective e0.symm.toMonoidHom e0.symm.surjective
  have hbo0 : Odd (Nat.card (B0 ⧸ NB0)) := by
    rw [Nat.card_congr e0.toEquiv]
    exact hodd0
  obtain ⟨Xodd0, hoRat0⟩ := rational_odd_extension N0 B0
    (le_quotientPreimage N0 Eodd0) theta0 hbo0 hBo0 hfield0 hi0
  have htK0 : theta0.field ≤ Kcommon := by rw [hfield0]; exact bot_le
  have hoK0 : Xodd0.val.field ≤ Kcommon := by rw [hoRat0]; exact bot_le
  obtain ⟨Z0, hZ20, hZo0, hfix0⟩ :=
    CyclicJoiningFixedFieldR29.exists_fixed_extension N0 theta0 Kcommon htK0 hB0 hi0
      E20 Eodd0 hcomp0 X20 Xodd0 (hX20.trans hK0) hoK0
  refine ⟨Z0, ?_⟩
  intro tau htau
  exact congrArg Subtype.val (hfix0 tau htau)

private theorem input_witness
    {X0 : Type*} [Group X0] (sigma0 : X0 →* X0) (f0 : ℕ) (hr0 : 0 < 2 * f0)
    [Finite (fixed sigma0 (2 * f0))] (chi0 : Irr (fixed sigma0 (2 * f0)))
    (hinput0 : G2PlusOddExceptionalInputR29.Input sigma0 f0 hr0 chi0) (hodd0 : Odd f0) :
    ∃ X20 : OnPreimage (normal (automorphism sigma0 (2 * f0) hr0))
      (CyclicAutomorphismAmbient.normalCharacter (automorphism sigma0 (2 * f0) hr0) chi0)
      (Subgroup.zpowers ((generator (automorphism sigma0 (2 * f0) hr0)) ^ f0)),
      X20.val.field ≤ IntermediateField.adjoin ℚ
        {G2PrincipalParityResponseR28.negativeThreeRoot} :=
  hinput0 hodd0

include A in
/-- Both original local restrictions are joined to one K-fixed upper
extension. The odd local rationality is proved by odd duality. -/
theorem exists_original_upper (chi : Irr S) (hodd : Odd f)
    (hrat : chi.field = ⊥) (hinv : ∀ g : S, chi (phi g) = chi g)
    (hinput : G2PlusOddExceptionalInputR29.Input sigma f
      (Nat.mul_pos (by decide) hf) chi)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBO : BrauerRealisationInput (quotientPreimage N Eodd)) :
    ∃ Z : CharacterExtensions N (CyclicAutomorphismAmbient.normalCharacter phi chi),
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (cyclotomicField 3) tau →
          Irr.galoisConjugate hBA tau Z.val = Z.val := by
  let theta := CyclicAutomorphismAmbient.normalCharacter phi chi
  have htheta : theta.field = ⊥ := (CyclicAutomorphismAmbient.normalCharacter_field phi chi).trans hrat
  have hi : ∀ a : Ambient phi, ∀ n : N, theta (conjugationAction N a n) = theta n :=
    CyclicAutomorphismAmbient.normalCharacter_invariant phi chi hinv
  obtain ⟨hc2, hco, hcomp⟩ := quotient_factors sigma f hf A hodd
  have ho : Odd (Nat.card Eodd) := hco.symm ▸ hodd
  exact joined_rational_odd_extension (G0 := Ambient phi)
    N theta E2 Eodd hcomp ho htheta hi hBA hBO
    (IntermediateField.adjoin ℚ {G2PrincipalParityResponseR28.negativeThreeRoot})
    (cyclotomicField 3) negativeThree_field_le (hinput hodd)

include A in
/-- Original odd-f G2[1] matched representations with the literal C3 lower
character field. The full upper extension and fixedness are derived. -/
theorem exists_original_odd_matched
    (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (chi : Irr S) (hodd : Odd f) (hrat : chi.field = ⊥)
    (hinv : ∀ g : S, chi (phi g) = chi g)
    (hinput : G2PlusOddExceptionalInputR29.Input sigma f
      (Nat.mul_pos (by decide) hf) chi)
    (hcard : Nat.card S = (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBO : BrauerRealisationInput (quotientPreimage N Eodd))
    (hBH : BrauerRealisationInput (CyclicNormCarrier.carrier
      (G2OriginalTrivialLowerR28.lower sigma recognition f hf)
      (G2OriginalTrivialLowerR28.element sigma recognition f hf))) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization ⊤,
      P.pair.alpha.field = cyclotomicField 3 := by
  obtain ⟨Z, hfixed⟩ :=
    exists_original_upper sigma f hf A chi hodd hrat hinv hinput hBA hBO
  have hU : ∀ g : S, Z.val (SemidirectProduct.inl g) = chi g := by
    intro g
    have he := Z.property (normalEquiv phi g)
    simpa only [CyclicAutomorphismAmbient.normalCharacter_apply,
      MulEquiv.symm_apply_apply, CyclicAutomorphismAmbient.normalEquiv_val] using he
  exact ⟨G2OriginalKFixedMatchedR29.realization sigma recognition f hf A chi Z.val hU
    hcard hBA hBH hfixed,
    G2OriginalKFixedMatchedR29.lower_field sigma recognition f hf A chi Z.val hU
      hcard hBA hBH hfixed⟩

#check exists_original_upper
#check exists_original_odd_matched

end Feit.G2PlusOriginalOddConclusionR29

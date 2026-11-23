import Feit.G2PlusEvenOriginalCoverR30
import Feit.G2PlusPrincipalBlockAvailabilityInputR30
import Feit.PrincipalBlockOddExtensionR30
import Feit.FiniteCyclotomicFamily
import Feit.G2OriginalScalarMatchedPairR28
import Mathlib.Data.Nat.Factorization.Basic

/-! The original even G2[1] argument: the same prime and shared Sylow give
Dudas--Malle's cover, principal-block uniqueness gives invariance, and odd
extension gives a rational upper character. The lower group is the literal
pure outer complement with its trivial character. Published inputs supply
only the original group/character dictionaries and modular background. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2PlusOriginalEvenConclusionR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient CharacterExtensions
open G2OriginalPrincipalInterfacesR28 G2PlusEvenFixedSubgroupR30

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
  (chi : Irr (fixed sigma (2 * f))) (hrat : chi.field = ⊥)
  (hinv : ∀ g : fixed sigma (2 * f),
    chi (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf) g) = chi g)
  (hG : Nat.card (fixed sigma (2 * f)) =
    (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
  (hBA : BrauerRealisationInput
    (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))))
  (hDM : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
    DudasMallePrincipalExtensionInputR30.Input C)
  (hSerre : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
    C.SerreLatticeIndependenceInput)
  (hMember : G2PlusPrincipalBlockAvailabilityInputR30.Input sigma f
    (Nat.mul_pos (by decide) hf) chi)

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
local notation "S" => fixed sigma (2 * f)
local notation "N" => normal phi

include A hrat hinv hG hBA hDM hSerre hMember in
/-- The original character extends rationally by the displayed principal-block
uniqueness and odd-Hall argument, for the actual 2-primary factorization. -/
theorem exists_original_even_upper (a b : ℕ) (ha : 0 < a) (hodd : Odd b)
    (hfactor : f = 2 ^ a * b)
    (hRee : Nat.card (fixed sigma b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1))
    (hB2 : BrauerRealisationInput (preimage phi b)) :
    ∃ U : CharacterExtensions N (CyclicAutomorphismAmbient.normalCharacter phi chi),
      U.val.field = ⊥ := by
  classical
  have hb : 0 < b := by
    by_contra! hn
    have hz : b = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, mul_zero] at hfactor
    omega
  obtain ⟨ell, hell, hbound, horder3, _, D, hcover⟩ :=
    G2PlusEvenOriginalCoverR30.exists_same_prime_cover sigma f a b hf ha hodd hfactor hRee hG
  letI : Fact ell.Prime := ⟨hell⟩
  letI : CommGroup ((Ambient phi) ⧸ N) := IsCyclic.commGroup
  let B2 := preimage phi b
  letI : B2.Normal := inferInstance
  let N2 := normalInPreimage phi b
  let theta := CyclicAutomorphismAmbient.normalCharacter phi chi
  have hNB : N ≤ B2 := le_quotientPreimage N (outerSubgroup phi b)
  letI : IsCyclic (Ambient phi ⧸ B2) :=
    isCyclic_of_surjective (QuotientGroup.map N B2 (MonoidHom.id _) hNB)
      (QuotientGroup.map_surjective_of_surjective N B2 (MonoidHom.id _)
        QuotientGroup.mk_surjective hNB)
  let theta2 := CharacterExtensions.normalCharacter N theta B2 hNB
  let e := preimageQuotientEquiv N (outerSubgroup phi b)
  letI : IsCyclic (B2 ⧸ N2) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  letI : Fintype (Irr B2) := Fintype.ofFinite _
  obtain ⟨R⟩ := hB2.finiteFamily_nonempty (fun eta : Irr B2 => eta)
  letI : NumberField (cyclotomicField R.index) := R.field_numberField
  let C := GlobalBrauerResidueConvention.choose ell
  obtain ⟨bN, bB, hbN, hbB, htheta2⟩ :=
    hMember b ell R.index C R.index_pos R.exponent_dvd hbound horder3
  have hmodels : ∀ eta : Irr B2, ∃ d : ℕ,
      ∃ rho : Representation (cyclotomicField R.index) B2 (Fin d → cyclotomicField R.index),
        ∀ x, (rho.character x : ℂ) = eta x := by
    intro eta
    exact ⟨eta.realization.degree, R.representation eta, R.affords eta⟩
  have hindex : ¬ ell ∣ N2.index :=
    G2PlusEvenOriginalCoverR30.prime_not_dvd_index sigma f a b hf hb hfactor A.order ell hell hbound
  obtain ⟨X2, hX2, hfield, hunique⟩ :=
    hDM ell C (cyclotomicField R.index) B2 N2 bN bB theta2 D hmodels hbN hbB
      htheta2 inferInstance hindex hcover
  have htheta : theta.field = ⊥ :=
    (CyclicAutomorphismAmbient.normalCharacter_field phi chi).trans hrat
  have htheta2field : theta2.field = ⊥ :=
    (CharacterExtensions.normalCharacter_field N theta B2 hNB).trans htheta
  have hi : ∀ x : Ambient phi, ∀ n : N, theta (conjugationAction N x n) = theta n :=
    CyclicAutomorphismAmbient.normalCharacter_invariant phi chi hinv
  have hquot : Odd (Nat.card (Ambient phi ⧸ B2)) := by
    rw [(G2PlusEvenOriginalCoverR30.quotient_cardinalities sigma f a b hf hb hfactor A.order).2]
    exact hodd
  obtain ⟨U, hU, _⟩ :=
    PrincipalBlockOddExtensionR30.exists_rational_extension C (cyclotomicField R.index)
      N B2 hNB theta hquot hBA (hSerre ell C) bB hbB X2 hX2 hunique hi
      (hfield.trans htheta2field)
  exact ⟨U, hU⟩

include A hrat hinv hG hBA hDM hSerre hMember in
/-- The original even branch has the literal pure-outer lower group and
trivial lower character, hence rational lower field. -/
theorem exists_original_even_matched_of_factor (a b : ℕ) (ha : 0 < a) (hodd : Odd b)
    (hfactor : f = 2 ^ a * b)
    (hRee : Nat.card (fixed sigma b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1))
    (hB2 : BrauerRealisationInput (preimage phi b))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization ⊤, P.pair.alpha.field = ⊥ := by
  obtain ⟨U, hfield⟩ := exists_original_even_upper sigma f hf A chi hrat hinv hG hBA hDM
    hSerre hMember a b ha hodd hfactor hRee hB2
  have hU : ∀ g : S, U.val (SemidirectProduct.inl g) = chi g := by
    intro g
    have he := U.property (normalEquiv phi g)
    simpa only [CyclicAutomorphismAmbient.normalCharacter_apply,
      MulEquiv.symm_apply_apply, CyclicAutomorphismAmbient.normalEquiv_val] using he
  have hRat : ∀ x : Ambient phi, ∃ c : ℚ, U.val x = (c : ℂ) := by
    intro x
    have hx : U.val x ∈ U.val.field := mem_characterField U.val x
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hfield ▸ hx)
    exact ⟨c, hc.symm⟩
  let geo := G2OriginalScalarComplementR28.equal_geometry sigma f (Nat.mul_pos (by decide) hf) A
  have hc := G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f (Nat.mul_pos (by decide) hf) A
  have himage := G2OriginalFaithfulAmbientR28.action_image sigma f (Nat.mul_pos (by decide) hf) A
  exact ⟨G2OriginalScalarMatchedPairR28.realization phi chi U.val hU hRat geo hc hBA hBH ⊤ himage,
    G2OriginalScalarMatchedPairR28.realization_lower_field phi chi U.val hU hRat geo hc hBA hBH ⊤ himage⟩

include A hrat hinv hG hBA hDM hSerre hMember in
/-- The exact even-f manuscript conclusion, with its factorization derived. -/
theorem exists_original_even_matched (heven : Even f)
    (hRee : ∀ b : ℕ, 0 < b → Odd b → b ∣ 2 * f →
      Nat.card (fixed sigma b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1))
    (hB2 : ∀ b : ℕ, BrauerRealisationInput (preimage phi b))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization ⊤, P.pair.alpha.field = ⊥ := by
  obtain ⟨a, b, hodd, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd hf.ne'
  have ha : 0 < a := by
    by_contra! hn
    have hz : a = 0 := Nat.eq_zero_of_le_zero hn
    have heq : f = b := by simpa only [hz, pow_zero, one_mul] using hfactor
    exact (Nat.not_even_iff_odd.mpr hodd) (heq ▸ heven)
  have hb : 0 < b := by
    by_contra! hn
    have hz : b = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, mul_zero] at hfactor
    omega
  exact exists_original_even_matched_of_factor sigma f hf A chi hrat hinv hG hBA hDM
    hSerre hMember a b ha hodd hfactor (hRee b hb hodd (even_divisibility hfactor)) (hB2 b) hBH

#check exists_original_even_upper
#check exists_original_even_matched_of_factor
#check exists_original_even_matched

end Feit.G2PlusOriginalEvenConclusionR30

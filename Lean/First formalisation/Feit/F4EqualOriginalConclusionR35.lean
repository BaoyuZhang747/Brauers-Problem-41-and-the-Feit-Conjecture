import Feit.F4EqualOriginalTraceR35
import Feit.F4EqualJoinedUpperR35
import Feit.F4EqualOriginalCharacterR35
import Feit.F4EqualOriginalCoefficientsR35
import Feit.F4EqualFixedThreeLowerR35

/-! Original equal-label F4 conclusions for the same canonical Jordan family.
The geometric inputs are the actual constant and varying raw actions and the
two precisely cited normalized induction comparisons. The coefficient sign,
character rationality, invariance, virtual selection, complementary joining,
full-automorphism extension and matched relation are derived in this order. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
namespace Feit.F4EqualOriginalConclusionR35
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open ClassicalCompactSupportInterfaceR8 IsotypicStabilizerTraceR2
open CharacterExtensions F4EqualOriginalPeriodR34
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma (2 * f))]

local notation "hr" => Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf
local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr
local notation "A0" => Ambient gamma
local notation "N" => normal gamma
local notation "E0" => Subgroup.zpowers (generator gamma ^ threePart f)
local notation "E3" => Subgroup.zpowers (generator gamma ^ (2 * cofactor f))
local notation "B0" => quotientPreimage N E0
local notation "N0" => Subgroup.subgroupOf N B0
local notation "K3" => cyclotomicField 3
local notation "normalTrace" chi => CharacterExtensions.normalCharacter N
  (CyclicAutomorphismAmbient.normalCharacter gamma chi) B0 (le_quotientPreimage N E0)

local instance torusFintype {H : Type} [Group H] [Finite H] (T : Subgroup H) :
    Fintype T := Fintype.ofFinite T

/-- Census, a K3-valued extension on literal Aut(S), and the full matched relation. -/
theorem exists_original_equal_conclusions
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    {D : Type} [Group D] (q : ℕ) (hq : 2 ≤ q) (F : MulAut D)
    (s : fixedSubgroup F) (hs : orderOf s = 3) (phi : MulAut S)
    (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phi 3
      (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2)))
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hswap : ∀ a b : Fin 3, ∀ g : S,
      J.character s (b, a) (gamma g) = J.character s (a, b) g)
    (label : Fin 3)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (C : PublishedCompactSupport k 2) (Y Yvarying : Geometry k)
    (ell : CoefficientPrime 2) {H : Type} [Group H] [Finite H]
    (action : H →* CategoryTheory.Aut Y.obj)
    (T : Subgroup H) (eta : Irr T)
    (hetaDegree : eta.degree = 1) (hetaField : eta.field ≤ K3)
    (j : B0 →* stabilizer T eta)
    (varyingAction : (N0 × T) →* CategoryTheory.Aut Yvarying.obj)
    (R : VirtualCharacter N0)
    (hBorel : ∀ n : N0,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Y ell action (inclusion T eta (j (n : B0)) * t⁻¹) =
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Yvarying ell varyingAction (n, t⁻¹))
    (hTaylor : ∀ n : N0,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
        eulerTrace C Yvarying ell varyingAction (n, t) = VirtualCharacter.character R n)
    (hInt : IntegerTraceInput C)
    {W : Type} [Group W] (e : W ≃* Equiv.Perm (Fin 3))
    (weyl : W) (hweyl : orderOf weyl = 3) (c d : Fin 3 → ℤ)
    (hc : ∑ i, (c i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({weyl ^ cofactor f} : Set W)) : ℤ))
    (hd : ∑ i, (d i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({(weyl⁻¹) ^ cofactor f} : Set W)) : ℤ))
    (ec ed epsilon : ℤ) (hec : ec ^ 2 = 1) (hed : ed ^ 2 = 1)
    (hepsilon : epsilon ^ 2 = 1)
    (hc0 : c 0 = 1) (hc2 : c 2 = ec) (hd0 : d 0 = 1) (hd2 : d 2 = ed)
    (hcomparison : ∀ a b : Fin 3,
      R (normalTrace (J.character s (a, b))) = epsilon * (c a * d b))
    (z12 : fixed sigma 1) (hz12 : orderOf z12 = 12)
    (hBA : BrauerRealisationInput A0)
    (hBH : ∀ U : Subgroup A0, BrauerRealisationInput U)
    (hBN0 : BrauerRealisationInput N0)
    (hBQ0 : BrauerRealisationInput (B0 ⧸ N0)) :
    Nat.card (Set.range (fun i : Fin 3 => J.character s (i, i))) = 3 ∧
    ∃ Z : Irr (MulAut S),
      (∀ g : S, Z (MulAut.conj g) = J.character s (label, label) g) ∧
      Z.field ≤ K3 ∧
      Nonempty (CyclotomicMatchedPairRealization S
        (J.character s (label, label)).realization ⊤) := by
  have hdiag : Function.Injective (fun i : Fin 3 => J.character s (i, i)) := by
    intro i j hij
    exact congrArg Prod.fst (J.injective hij)
  have hcount : Nat.card (Set.range (fun i : Fin 3 => J.character s (i, i))) = 3 := by
    rw [Nat.card_range_of_injective hdiag]
    simp
  let chi := J.character s (label, label)
  let theta := CyclicAutomorphismAmbient.normalCharacter gamma chi
  have hnormal : theta.field = ⊥ ∧
      ∀ a : A0, ∀ n : N, theta (conjugationAction N a n) = theta n := by
    rcases hshape with he | he
    · subst degree
      exact F4EqualOriginalCharacterR35.split_normal_data q hq F s hs phi gamma
        J w hw hLang hswap label
    · subst degree
      exact F4EqualOriginalCharacterR35.unitary_normal_data q hq F s hs phi gamma
        J w hw hLang hswap label
  obtain ⟨_, hE3, hcomp⟩ := original_period_complement f hf (generator gamma)
    ((generator_order gamma).trans A.order) ((quotient_card gamma).trans A.order)
  have hodd : Odd (Nat.card E3) := by
    rw [hE3]
    exact (period_data f hf).2.2.2.1
  let beta := F4EqualVirtualProjectorR35.projected T eta j
    (F4EqualCohomologyR35.omega C Y ell action)
  have hpair := F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons
    C Y Yvarying ell action T eta j N0 varyingAction R hetaDegree hBorel hTaylor
    (normalTrace chi)
  have hsign : R (normalTrace chi) = 1 ∨ R (normalTrace chi) = -1 := by
    exact F4EqualOriginalCoefficientsR35.original_coefficients_pm_one
      e weyl hweyl f hf c d hc hd ec ed epsilon hec hed hepsilon hc0 hc2 hd0 hd2
      (Equiv.refl (Fin 3 × Fin 3))
      (fun p => R (normalTrace (J.character s p)))
      (fun p => hcomparison p.1 p.2) (label, label)
  have hfixed : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K3 tau →
        VirtualCharacter.galois (hBH B0) tau beta = beta := by
    intro tau hfix
    exact F4EqualCohomologyR35.projected_galois_fixed C Y ell action
      (by decide : Nat.Prime 2) hInt T eta j K3 hetaField (hBH B0) tau hfix
  obtain ⟨Z, hZfield, _⟩ := F4EqualJoinedUpperR35.exists_fixed_upper_of_signed_pairing
    N theta E0 E3 hcomp hodd hnormal.1 hnormal.2 hBA (hBH B0) hBN0 hBQ0
    (hBH (quotientPreimage N E3)) K3 (cyclotomicField_le_closure (by decide))
    beta (R (normalTrace chi)) hsign hpair hfixed
  have hZnormal : ∀ g : S, Z.val (SemidirectProduct.inl g) = chi g := by
    intro g
    have he := Z.property (normalEquiv gamma g)
    simpa only [theta, CyclicAutomorphismAmbient.normalCharacter_apply,
      MulEquiv.symm_apply_apply, CyclicAutomorphismAmbient.normalEquiv_val] using he
  have hmatched := F4EqualFixedThreeLowerR35.matched_of_K3_upper sigma f hr A
    z12 hz12 chi Z.val hZnormal hZfield hBA hBH
  let Zaut := VirtualFiberProduct.pullbackIrr A.equivalence.symm Z.val
  refine ⟨hcount, Zaut, ?_, ?_, hmatched⟩
  · intro g
    change VirtualFiberProduct.pullbackIrr A.equivalence.symm Z.val (MulAut.conj g) = chi g
    rw [VirtualFiberProduct.pullbackIrr_apply, ← A.normal_value g, MulEquiv.symm_apply_apply]
    exact hZnormal g
  · change (VirtualFiberProduct.pullbackIrr A.equivalence.symm Z.val).field ≤ K3
    rw [VirtualCentralizer.pullbackIrr_field]
    exact hZfield

end Feit.F4EqualOriginalConclusionR35

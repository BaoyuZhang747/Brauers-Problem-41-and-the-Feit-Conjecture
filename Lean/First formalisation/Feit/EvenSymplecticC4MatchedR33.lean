import Feit.EvenSymplecticC4LowerR33
import Feit.TrialityUnipotentConclusionR33
import Feit.G2OriginalIsolatedOddR29

/-! Internal matching for the ordinary-period even-symplectic C4 construction.
The original HC callers construct the upper character and signed root before
using this adapter. Its lower parameter and line are native deductions on
the same prescribed SL3 embedding, not additional cited hypotheses. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenSymplecticC4MatchedR33
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open TrialityUnipotentMatricesR33 TrialityUnipotentEvenNormR33
open FieldPrimeCyclicTwelveMatricesR32
open scoped MatrixGroups

variable {S : Type*} [Group S] [Fintype S]

/-- Match an already constructed HC upper with the native signed lower line.
This is an internal assembly lemma; original callers discharge the upper
return and the signed-root choice from the original HC data. -/
theorem exists_matched
    (phi : MulAut S) (f : ℕ) (A : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hK4 : K = cyclotomicField 4)
    (alpha : cyclotomicClosureˣ)
    (hchoice : alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1)
    (chi : Irr S) (hinv : ∀ s, chi (phi s) = chi s)
    {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k]
    [Algebra F k] [CharP k 2]
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (sigma (F := F) (k := k)).toRingHom M))
    (hf : Module.finrank F k = f)
    (hA : BrauerRealisationInput (Ambient phi))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (Z : Irr (Ambient phi)) (hZn : ∀ g, Z (SemidirectProduct.inl g) = chi g)
    (hreturns : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hA tau.val Z =
          Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        (ell (generator phi) : ℂ) =
          ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  let u : S := iota (charTwoUnipotent (0 : k))
  obtain ⟨hu, hfu, hcomm, _, _⟩ := original_even (k := k) (S := S)
    iota hiota phi (sigma (F := F) (k := k)) he
  have hlower : ∃ x : S, Commute x u ∧
      word phi x ^ f ∈ lower phi u ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi u x alpha) := by
    rcases hchoice with hpos | hneg
    · subst alpha
      refine ⟨1, Commute.one_left u, ?_, ?_⟩
      · simpa only [A.order] using TrialityC4MatchedPairR33.positive_word_power phi u
      · exact EvenSymplecticC4LowerR33.positive phi u hu hfu f A.order
    · obtain ⟨c, _, hp, hd⟩ := EvenSymplecticC4LowerR33.negative
        iota hiota phi he f hf A.order alpha hneg
      refine ⟨(iota.comp additiveHom) c, hcomm c, ?_, hd⟩
      rw [hp]
      change SemidirectProduct.inl (u ^ 2) ∈
        Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi)
      rw [map_pow]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨x, hx, hp, ⟨low⟩⟩ := hlower
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi) := by
    rw [G2OriginalIsolatedOddR29.action_eq phi f A]
    exact A.equivalence.injective
  have hpw : word phi x ^ orderOf phi ∈ lower phi u := by rwa [A.order]
  obtain ⟨P, hcard, hcyclic, hdegree, hfaithful, hfield⟩ :=
    TrialityC4MatchedPairR33.matched_of_same_upper phi u x hu hfu hx hfaith hpw
      alpha low chi Z hZn hA (hBH (CyclicNormCarrier.carrier (lower phi u) (word phi x))) (by
        intro tau hfix
        have hfixK : FixesFieldInCyclotomicClosure K tau := by rwa [hK4]
        let t : (IntermediateField.restrict hK).fixingSubgroup :=
          ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
            ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
        obtain ⟨ell, heq, hvalue⟩ := hreturns t
        refine ⟨ell, heq, ?_⟩
        apply Units.ext
        rw [hvalue]
        simp only [CyclotomicKummerCocycle.complexRatio, Units.coe_map]
        rw [CyclotomicKummerCocycle.ratio_val]
        rfl)
  exact ⟨TrialityUnipotentConclusionR33.ofPair (hBA := hA) (hBH := hBH)
    (CyclicNormCarrier.carrier (lower phi u) (word phi x)) P
    hcard hcyclic hdegree hfaithful hfield
    ((G2OriginalIsolatedOddR29.action_image phi f A).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top phi f A chi hinv).symm)⟩

end Feit.EvenSymplecticC4MatchedR33

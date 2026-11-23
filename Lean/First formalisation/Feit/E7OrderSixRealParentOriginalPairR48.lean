import Feit.E7OrderSixRealConductorR48
import Feit.E7RationalParentInvarianceR43
import Feit.E7DiagonalSamePairR43
import Feit.E7NaturalFullActorCoverR43

/-! Same real-parent original cover pair for the fixed order-six branch.
Reality, degree at most two and the twelfth-cyclotomic bound are intermediate
conclusions of the original Jordan/adjoint calculation. They construct one
extension with its exact odd-middle field; this SAME extension then enters
the retained diagonal carrier and natural full-actor cover construction.
RawCarrier and exact ordinary/basic-set inputs remain explicit here; the
original torus/Levi geometry caller is separate. No exact Q(sqrt3) premise. -/

noncomputable section
namespace Feit.E7OrderSixRealParentOriginalPairR48
open NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2

variable {A U : Type} [Group A] [Finite A] [Group U] [Finite U]

theorem exists_original_cover_pair
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (phi : A) (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (chi : Irr D) (rho : Irr S)
    (hrestrict : ∀ s : S, chi ⟨s.val, hSD s.property⟩ = rho s)
    (hreal : ∀ d, star (chi d)=chi d)
    (hdegree : Module.finrank ℚ chi.field≤2)
    (hcyclotomic : chi.field≤cyclotomicField 12)
    (hfield : ∀ d : D, chi (MulAut.conjNormal phi d) = chi d)
    (a m p : ℕ) [NeZero p]
    (ho : orderOf phi = 2 ^ a * m) (hm : Odd m)
    (hp : Odd p) (hBp : Nat.Coprime 24 p)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hB : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (Cprime : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3*p →
      letI : Fact ell.Prime := ⟨hell⟩
      (Cprime ell hell).SerreLatticeIndependenceInput ∧
        (Cprime ell hell).NavarroStableTraceInput D)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3*p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt D (complement phi m) chi ell (Cprime ell hell)))
    (hcentralizer : Subgroup.centralizer (S : Set A) = ⊥)
    (raw : ∀ j : Fin (2 ^ a), E7DiagonalSamePairR43.RawCarrier S D phi
      (cyclotomicField (24 * p))
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a)) ^ (j : ℕ)))
    (hfull : Function.Surjective (conjugationAction S))
    (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
    (theta : OrdinaryIrreducibleCharacter U)
    (hchar : ∀ u, theta.character u = rho (C.projection u)) :
    ∃ Q : CyclotomicMatchedPairRealization U theta theta.automorphismStabilizer,
      Q.pair.alpha.field = cyclotomicField (24 * p) := by
  have hinv := E7RationalParentInvarianceR43.ambient_fixed D phi hsplit chi hfield
  have hbase (ell : ℕ) (hell : ell.Prime) (h2 : ell≠2) (h3p : ¬ ell∣3*p) :
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 chi.field)=1 := by
    letI : Fact ell.Prime := ⟨hell⟩
    have h12 : ¬ ell∣12 := by
      intro hd
      have hd' : ell∣(2*2)*3 := by simpa using hd
      rcases hell.dvd_mul.mp hd' with h4|h3
      · rcases hell.dvd_mul.mp h4 with htwo|htwo
        · exact h2 (((Nat.dvd_prime (by decide)).mp htwo).resolve_left hell.ne_one)
        · exact h2 (((Nat.dvd_prime (by decide)).mp htwo).resolve_left hell.ne_one)
      · exact h3p (dvd_mul_of_dvd_left h3 p)
    exact CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
      12 ell h12 chi.field hcyclotomic
  obtain ⟨XD, hmiddle, hbound, _hconductor⟩ :=
    E7OrderSixRealConductorR48.exists_same_real_parent_extension D phi hsplit a m ho hm
      hA hD hB chi hreal hinv hdegree p (NeZero.pos p) hbase Cprime hpublished hsets
  let X : CharacterExtensions S rho := ⟨XD.val, fun s =>
    (XD.property ⟨s.val, hSD s.property⟩).trans (hrestrict s)⟩
  have hgen (q : A ⧸ D) : q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi) := by
    obtain ⟨x, rfl⟩ := (ComplementQuotientLines.quotientEquiv D
      (Subgroup.zpowers phi) hsplit).surjective q
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp x.property
    rw [ComplementQuotientLines.quotientEquiv_apply, ← hz, map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z
  have hcard : Nat.card (A ⧸ D) = 2 ^ a * m := by
    rw [← Nat.card_congr (ComplementQuotientLines.quotientEquiv D
      (Subgroup.zpowers phi) hsplit).toEquiv, Nat.card_zpowers, ho]
  have hX : X.val.field ≤ cyclotomicField (24 * 2 ^ a * p) := hbound
  have hbasefield : chi.field≤cyclotomicField (24*p) :=
    hcyclotomic.trans (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (by decide : 12∣24) p))
  have hvalues (b : (D ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A)) :
      X (b : A) ∈ cyclotomicField (24 * p) := by
    have hv : (CharacterExtensions.restriction D chi (overgroup D phi (2^a))
        le_sup_left XD).val b ∈
        (CharacterExtensions.restriction D chi (overgroup D phi (2^a)) le_sup_left XD).val.field :=
      mem_characterField _ b
    have heval : (CharacterExtensions.restriction D chi (overgroup D phi (2^a))
        le_sup_left XD).val b=XD.val (b : A) :=
      CharacterExtensions.restriction_apply D chi (overgroup D phi (2^a)) le_sup_left XD b
    have hv' : XD.val (b : A) ∈
        (CharacterExtensions.restriction D chi (overgroup D phi (2^a)) le_sup_left XD).val.field :=
      heval ▸ hv
    exact hbasefield (hmiddle ▸ hv')
  obtain ⟨H, P, hPfield, _hPdim, _hPupper⟩ :=
    E7DiagonalSamePairR43.exists_same_pair S D hSD rho X hA phi a 24 m p
      hgen hcard (by decide) hp hBp hX hvalues hcentralizer raw
  have hchar' (u : U) : theta.character u = rho.realization.character (C.projection u) := by
    rw [rho.realization_character]
    exact hchar u
  refine ⟨E7NaturalFullActorCoverR43.realization P hfull C hS theta hchar', ?_⟩
  exact (E7NaturalFullActorCoverR43.realization_lower_field P hfull C hS theta hchar').trans hPfield

end Feit.E7OrderSixRealParentOriginalPairR48

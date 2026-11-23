import Feit.E7RationalParentConductorR43
import Feit.E7RationalParentInvarianceR43
import Feit.E7DiagonalSamePairR43
import Feit.E7NaturalFullActorCoverR43

/-!
# Original rational-parent construction through the full cover actor

The original rational, field-fixed adjoint character restricts irreducibly to
S. Construct its ambient extension, obtain both exact conductor-field bounds,
construct a diagonal carrier pair, and pull that pair to the prescribed
inflated cover character. Every step uses the same X. The actual source
basic sets and raw product/torus carrier geometry remain explicit original
obligations; no extension or matched-pair conclusion is an input.
-/

noncomputable section
namespace Feit.E7RationalParentOriginalPairR43
open NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2

variable {A U : Type} [Group A] [Finite A] [Group U] [Finite U]

theorem exists_original_cover_pair
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (phi : A) (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (chi : Irr D) (rho : Irr S)
    (hrestrict : ∀ s : S, chi ⟨s.val, hSD s.property⟩ = rho s)
    (hrational : chi.field = ⊥)
    (hfield : ∀ d : D, chi (MulAut.conjNormal phi d) = chi d)
    (a m B p r : ℕ) [NeZero B] [NeZero p]
    (ho : orderOf phi = 2 ^ a * m) (hm : Odd m)
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (hr : 0 < r) (hnumber : 8 * r = B * p)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hB : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (Cprime : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (Cprime ell hell).SerreLatticeIndependenceInput ∧
        (Cprime ell hell).NavarroStableTraceInput D)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt D (complement phi m) chi ell (Cprime ell hell)))
    (hcentralizer : Subgroup.centralizer (S : Set A) = ⊥)
    (raw : ∀ j : Fin (2 ^ a), E7DiagonalSamePairR43.RawCarrier S D phi
      (cyclotomicField (B * p))
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a)) ^ (j : ℕ)))
    (hfull : Function.Surjective (conjugationAction S))
    (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
    (theta : OrdinaryIrreducibleCharacter U)
    (hchar : ∀ u, theta.character u = rho (C.projection u)) :
    ∃ Q : CyclotomicMatchedPairRealization U theta theta.automorphismStabilizer,
      Q.pair.alpha.field = cyclotomicField (B * p) := by
  have hinv := E7RationalParentInvarianceR43.ambient_fixed D phi hsplit chi hfield
  obtain ⟨XD, hmiddle, hbound, _hconductor⟩ :=
    E7RationalParentConductorR43.exists_same_extension D phi hsplit a m ho hm hA hD hB
      chi hrational hinv r hr Cprime hpublished hsets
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
  have hindex : 8 * 2 ^ a * r = B * 2 ^ a * p := by
    calc
      8 * 2 ^ a * r = (8 * r) * 2 ^ a := by ring
      _ = B * 2 ^ a * p := by rw [hnumber]; ring
  have hX : X.val.field ≤ cyclotomicField (B * 2 ^ a * p) := by
    change XD.val.field ≤ _
    rwa [hindex] at hbound
  have hvalues (b : (D ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A)) :
      X (b : A) ∈ cyclotomicField (B * p) :=
    (show (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField (B * p) from bot_le) (hmiddle b)
  obtain ⟨H, P, hPfield, _hPdim, _hPupper⟩ :=
    E7DiagonalSamePairR43.exists_same_pair S D hSD rho X hA phi a B m p
      hgen hcard hfour hp hBp hX hvalues hcentralizer raw
  have hchar' (u : U) : theta.character u = rho.realization.character (C.projection u) := by
    rw [rho.realization_character]
    exact hchar u
  refine ⟨E7NaturalFullActorCoverR43.realization P hfull C hS theta hchar', ?_⟩
  exact (E7NaturalFullActorCoverR43.realization_lower_field P hfull C hS theta hchar').trans hPfield

end Feit.E7RationalParentOriginalPairR43

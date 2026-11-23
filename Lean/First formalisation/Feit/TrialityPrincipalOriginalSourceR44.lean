import Feit.TrialityPrincipalOriginalMatchedR33

/-! Six original 3D4 principal unipotent characters. GM Table4.8 supplies
the relative G2 Weyl group and parameters q^3,q; the HC multiplicity theorem
supplies its degrees 1,1,1,1,2,2 in the actual torus induction. GM Table4.10
supplies the six actual rational labels. The original chi is selected from
that bijection, its nonzero occurrence is derived, and the retained actual
SL3 fixed-element and principal matched-pair constructions are reused.
The full original HC geometric/Hecke source remains explicit; no extension,
matched relation or chosen-chi occurrence is a published input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityPrincipalOriginalSourceR44
open Representation CyclicAutomorphismAmbient
open scoped MatrixGroups
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32

variable {A W Q K : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : K → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : K → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : K)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
    BrauerRealisationInput H)

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)


def principalMultiplicity (i : Fin 6) : ℕ := if i.val < 4 then 1 else 2

theorem principalMultiplicity_ne_zero (i : Fin 6) : principalMultiplicity i ≠ 0 := by
  simp only [principalMultiplicity]
  split <;> decide

include source hP hL hU hAmbient hBH in
theorem original_principal_from_actual_labels
    (hdim : dimension k = 1)
    (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
    (principalSeries : Set (Irr S)) (labels : Fin 6 ≃ principalSeries)
    (hfield : ∀ i, (labels i).val.field = ⊥)
    (hHC : ∀ i, Feit.characterInnerProduct
      (Representation.ind P.subtype Z).character ((labels i).val : S → ℂ) =
        (principalMultiplicity i : ℂ))
    (chi : Irr S) (hchi : chi ∈ principalSeries)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (phi) (3 * f))
    (u : S) (hu : orderOf u = 4) (hfu : (phi) u = u) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  let i := labels.symm ⟨chi,hchi⟩
  have he : (labels i).val = chi := congrArg Subtype.val (labels.apply_symm_apply ⟨chi,hchi⟩)
  have hrat : chi.field = ⊥ := by rw [← he]; exact hfield i
  have hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype Z).character (chi : S → ℂ) ≠ 0 := by
    rw [← he,hHC]
    exact Nat.cast_ne_zero.mpr (principalMultiplicity_ne_zero i)
  exact TrialityPrincipalOriginalMatchedR33.exists_original_principal_matched
    D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
    hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
    hdim hrho chi hrat hocc recognition u hu hfu

variable (hdim : dimension k = 1)
  (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
  (principalSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F))) (labels : Fin 6 ≃ principalSeries)
  (hfield : ∀ i, (labels i).val.field = ⊥)
  (hHC : ∀ i, Feit.characterInnerProduct
    (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor (rho k))).character ((labels i).val : SkewFixedPoints.fixedSubgroup F → ℂ) =
      (principalMultiplicity i : ℂ))
  (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchi : chi ∈ principalSeries)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (3 * f))

include source hP hL hU hdim hrho hfield hHC hchi recognition in
theorem original_odd_principal_source {k0 : Type*} [Field k0]
    (iota : SL(3, k0) →* S) (hiota : Function.Injective iota)
    (sigma0 : k0 ≃+* k0)
    (he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M))
    (hodd : (2 : k0) ≠ 0) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  obtain ⟨hu,hfu⟩ := TrialityUnipotentMatricesR33.original_odd iota hiota (phi) sigma0 he hodd
  exact original_principal_from_actual_labels
    D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
    hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
    hdim hrho principalSeries labels hfield hHC chi hchi recognition
    (iota TrialityUnipotentMatricesR33.oddMatrix) hu hfu

include source hP hL hU hdim hrho hfield hHC hchi recognition in
theorem original_even_principal_source {k0 : Type*} [Field k0] [CharP k0 2]
    (iota : SL(3, k0) →* S) (hiota : Function.Injective iota)
    (sigma0 : k0 ≃+* k0)
    (he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M)) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  obtain ⟨hu,hfu,_⟩ := TrialityUnipotentMatricesR33.original_even iota hiota (phi) sigma0 he
  exact original_principal_from_actual_labels
    D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
    hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
    hdim hrho principalSeries labels hfield hHC chi hchi recognition
    (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k0))) hu hfu

end Feit.TrialityPrincipalOriginalSourceR44

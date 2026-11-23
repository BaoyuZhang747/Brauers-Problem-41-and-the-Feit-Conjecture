import Feit.CyclicNormReturnExponent
import Feit.CyclicNormCarrierGeometry
import Feit.CyclicNormCommonReturn

/-! The source cyclic norm-matching construction. One actual candidate is
selected from the prescribed extension's return at the constructed relative
cyclotomic generator. The same original upper representation and the actual
carrier line satisfy all four matched-pair clauses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormMatching

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary θ))
    (hA : BrauerRealisationInput A) {r : ℕ}
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ g : A, (R.character g : ℂ) = X g)
    (φ : A) (a B m p : ℕ) [NeZero B] [NeZero p]
    (hcomp : N.IsComplement' (Subgroup.zpowers φ)) (horder : orderOf φ = 2 ^ a * m)
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)

theorem restricted_field_le
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (φ ^ (2 ^ a)) : Subgroup A),
      X (b : A) ∈ cyclotomicField (B * p)) :
    (Irr.ofOrdinary θ).field ≤ cyclotomicField (B * p) := by
  apply characterField_le_iff.mpr
  intro n
  rw [← X.property n]
  exact hvalues ⟨(n : A), (show N ≤ N ⊔ Subgroup.zpowers (φ ^ (2 ^ a)) from
    le_sup_left) n.property⟩

include hA hR hfour hp hBp in
/-- The actual source conclusion. Perfectness and abelianness of the
candidate normal subgroups are unnecessary for this construction; the
stated centralization, power relation and scalar data suffice. -/
theorem exists_matched_pair
    (hX : X.val.field ≤ cyclotomicField (B * 2 ^ a * p))
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (φ ^ (2 ^ a)) : Subgroup A),
      X (b : A) ∈ cyclotomicField (B * p))
    (family : ∀ j : Fin (2 ^ a), Candidate N φ a B m p j)
    (hscalar : ∀ (j : Fin (2 ^ a)) (d : Subgroup.centralizer (N : Set A))
      (v : Fin r → cyclotomicClosure),
      R (d : A) v =
        (LinearCharacterGalois.closure (family j).beta
          ⟨(d : A), (family j).centralizer_le d.property⟩ : cyclotomicClosure) • v) :
    ∃ j : Fin (2 ^ a),
      ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (family j).subgroup (family j).lift) θ (conjugationImage N),
        P.alpha.field = cyclotomicField (B * p) ∧
        P.upperDimension = r ∧ HEq P.upper R ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation ((family j).line hcomp horder)) ∧
        N ⊓ CyclicNormCarrier.carrier (family j).subgroup (family j).lift = (family j).subgroup := by
  have hθ := restricted_field_le N θ X φ a B p hvalues
  have hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N φ) := by
    intro q
    rw [CyclicNormCarrier.split_quotient_generator N φ hcomp]
    trivial
  have hcard : Nat.card (A ⧸ N) = 2 ^ a * m :=
    (orderOf_eq_card_of_forall_mem_zpowers hgen).symm.trans
      ((CyclicNormCarrier.split_quotient_order N φ hcomp).trans horder)
  obtain ⟨j, hj⟩ := CyclicNormReturnExponent.exists_exponent a
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a))
    N (Irr.ofOrdinary θ) X hA φ hgen m hcard hfour hp hBp hθ hX hvalues
  let D := family j
  have hvalue : D.value = CyclicNormReturnExponent.rootUnit a
      (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a)) ^ (j : ℕ) := by
    apply Units.ext
    rfl
  have returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (D.alpha hcomp horder).field σ →
        Nonempty (CyclotomicCommonReturn N (CyclicNormCarrier.carrier D.subgroup D.lift)
          R (CyclotomicLinearCharacter.representation (D.line hcomp horder)) σ) := by
    intro σ hσ
    have hfixK : FixesFieldInCyclotomicClosure (cyclotomicField (B * p)) σ := by
      simpa only [D.alpha_field hcomp horder] using hσ
    let hK := (CyclicNormGeneratorLift.base_le a (B := B) (p := p)).trans
      (CyclicNormGeneratorLift.ambient_le a)
    let δ : (IntermediateField.restrict hK).fixingSubgroup :=
      ⟨σ, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (fun z hz =>
        hfixK z ((IntermediateField.mem_restrict hK z).mp hz))⟩
    let ℓ := CyclicNormExtensionReturns.returnLine N (Irr.ofOrdinary θ) X
      (cyclotomicField (B * p)) hK hθ hA δ
    have hβ : LinearCharacterGalois.coefficient σ D.beta = D.beta := by
      apply MonoidHom.ext
      intro x
      apply Units.ext
      rw [LinearCharacterGalois.coefficient_coe]
      have hf := hfixK (LinearCharacterGalois.closure D.beta x)
        (by
          rw [LinearCharacterGalois.closure_coe, ← D.field]
          exact mem_characterField (fun t => (D.beta t : ℂ)) x)
      rw [hf, LinearCharacterGalois.closure_coe]
    have hgenValue : ℓ (QuotientGroup.mk' N D.lift) =
        CyclotomicKummerCocycle.complexRatio D.value σ := by
      rw [D.lift_quotient, hvalue]
      have he := congrArg (fun f => f δ (QuotientGroup.mk' N φ)) hj
      exact he.trans (CyclotomicKummerCocycle.line_generator hgen
        (cyclotomicField (B * p)) hK _ _ δ)
    have hY := CyclicNormCarrier.coefficient_line_return N D.subgroup D.lift D.proper.le
      D.lift_centralizes (D.power_mem hcomp horder) D.beta D.value
      (D.value_power hcomp horder) σ ℓ hβ hgenValue
    exact CyclicNormCommonReturn.commonReturn N (Irr.ofOrdinary θ) X
      (cyclotomicField (B * p)) hK hθ hA R hR
      (CyclicNormCarrier.carrier D.subgroup D.lift) (D.line hcomp horder) δ hY
  let P := cyclotomicMatchedPairOfRepresentations N
    (CyclicNormCarrier.carrier D.subgroup D.lift) θ (D.alpha hcomp horder)
    (D.geometry hcomp horder) R (CyclotomicLinearCharacter.representation (D.line hcomp horder))
    (fun n => (hR (n : A)).trans (X.property n))
    (D.lower_affords hcomp horder) D.scalarCharacter
    (hscalar j) (D.lower_scalar hcomp horder) returns
  exact ⟨j, P, D.alpha_field hcomp horder, rfl, HEq.rfl, rfl, HEq.rfl,
    D.intersection hcomp horder⟩

include hA hR hfour in
/-- The source's omitted-p variant is the literal p=1 specialization. -/
theorem exists_matched_pair_without_p
    (hX : X.val.field ≤ cyclotomicField (B * 2 ^ a))
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (φ ^ (2 ^ a)) : Subgroup A),
      X (b : A) ∈ cyclotomicField B)
    (family : ∀ j : Fin (2 ^ a), Candidate N φ a B m 1 j)
    (hscalar : ∀ (j : Fin (2 ^ a)) (d : Subgroup.centralizer (N : Set A))
      (v : Fin r → cyclotomicClosure),
      R (d : A) v =
        (LinearCharacterGalois.closure (family j).beta
          ⟨(d : A), (family j).centralizer_le d.property⟩ : cyclotomicClosure) • v) :
    ∃ j : Fin (2 ^ a),
      ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (family j).subgroup (family j).lift) θ (conjugationImage N),
        P.alpha.field = cyclotomicField B ∧
        P.upperDimension = r ∧ HEq P.upper R ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation ((family j).line hcomp horder)) ∧
        N ⊓ CyclicNormCarrier.carrier (family j).subgroup (family j).lift = (family j).subgroup := by
  simpa only [Nat.mul_one] using exists_matched_pair N θ X hA R hR φ a B m 1
    hcomp horder hfour (by decide : Odd 1) (Nat.coprime_one_right B)
    (by simpa only [Nat.mul_one] using hX)
    (by simpa only [Nat.mul_one] using hvalues) family hscalar

end Feit.CyclicNormMatching

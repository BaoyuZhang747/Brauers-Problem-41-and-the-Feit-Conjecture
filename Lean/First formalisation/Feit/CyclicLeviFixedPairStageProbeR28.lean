import Feit.CommutantAmbientImageR28
import Feit.CyclicLeviFieldResponseR28
import Feit.CyclicLeviCharacterLineR28
import Feit.CommutantIsotypicConclusionR26
import Feit.CyclotomicComplexCharacterCompatibilityR25

/-! The fixed-pair conclusion on actual P/L/U data, conditional here only on
centrality of the prescribed field operator. The twisted geometric wrapper
derives that centrality from the separately cited support presentation. -/
noncomputable section
namespace Feit.CyclicLeviFixedPairStageProbeR28
open Representation CyclicAutomorphismAmbient
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
  (hU : U.map phi.toMonoidHom = U) {d : ℕ}
  (rho : Representation ℂ L (Fin d → ℂ)) (hirr : IsIrreducible rho)
  (Xi : Representation ℂ (carrier phi L 1) (Fin d → ℂ))
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l) = rho l)

local notation "Z" => inflate P L U hLP hUP hdis hfactor rho
local notation "R" => Representation.coind P.subtype (Z)
local notation "CP" => Representation.coindV P.subtype (Z)
local notation "C" => CyclicLeviFieldInductionR28.fieldUnit
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "cov" => CyclicLeviFieldInductionR28.field_conjugation
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "period" => CyclicLeviFieldInductionR28.field_period
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "H" => Module.End (MonoidAlgebra ℂ S) (Representation.asModule (R))
local notation "Phi" => AlgEquiv.symm (IntertwiningMap.equivAlgEnd (R))
local notation "XiP" => CyclicLiftLeviInflationExplicitR25.inflation
  phi P L U hLP hUP hdis hfactor hP hL hU Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (carrier phi P 1)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (carrier phi P 1)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced) (SemidirectProduct.inl : S →* Ambient phi)
local notation "NormalInd" => Representation.ind P.subtype (Z)
local notation "j" => CyclicLeviFieldInductionR28.inductionEquiv
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "Lambda" => CyclicLeviCharacterLineR28.sourceCharacter L rho hirr
local notation "Lhat" => CyclicLeviCharacterLineR28.lowerCharacter phi L rho hirr Xi hext
local notation "line" => transportedLine phi L 1 hL (Subgroup.one_mem _)
  (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))
local notation "proj" => (SemidirectProduct.rightHom : Ambient phi →* Subgroup.zpowers phi)

variable (hcomm : ∀ a : IntertwiningMap
    (Representation.coind P.subtype (inflate P L U hLP hUP hdis hfactor rho))
    (Representation.coind P.subtype (inflate P L U hLP hUP hdis hfactor rho)),
    Commute (Units.val (CyclicLeviFieldInductionR28.fieldUnit
      phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)) a.toLinearMap)
  (hAmbient : BrauerRealisationInput (Ambient phi))

include hcomm in
set_option Elab.async false in
theorem exists_fixed_pair (chi : Irr S)
    (hocc : Feit.characterInnerProduct (NormalInd).character (chi : S → ℂ) ≠ 0) :
    ∃ (Xhat : Irr (Ambient phi)) (W : Subrepresentation (Induced)),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers phi, ∀ g, chi (a.val g) = chi g) ∧
      (∀ x : IndSpace, x ∈ W.toSubmodule ↔
        (Representation.asModuleEquiv (NormalInduced)).symm x ∈
          isotypicComponent (MonoidAlgebra ℂ S) (Representation.asModule (NormalInduced))
            (Representation.asModule chi.realization.representation)) ∧
      (∀ a, Representation.character (k := ℂ) (V := W.toSubmodule) W.toRepresentation a =
        Feit.characterInnerProduct (NormalInd).character (chi : S → ℂ) * Xhat a) ∧
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (Lambda).field sigma →
        FixesFieldInCyclotomicClosure chi.field sigma →
        ∃ a : Subgroup.zpowers phi →* ℂˣ,
          (∀ h : carrier phi L 1, (sigma ((Lhat).closureValue h) : ℂ) =
            (a (h : Ambient phi).right : ℂ) * (Lhat) h) ∧
          Irr.galoisConjugate hAmbient sigma Xhat = Xhat.twist (a.comp (proj)) ∧
          ∀ a' : Subgroup.zpowers phi →* ℂˣ,
            (∀ h : carrier phi L 1, (sigma ((Lhat).closureValue h) : ℂ) =
              (a' (h : Ambient phi).right : ℂ) * (Lhat) h) → a' = a := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  let tau := chi.realization.representation
  letI : IsIrreducible tau := chi.realization.irreducible
  trace "FEIT_STAGE_01_BEFORE_INDUCTION_CHARACTER"
  have hind : (NormalInd).character = (R).character :=
    Representation.char_iso (FiniteIndexInductionEquiv.equiv P (Z))
  trace "FEIT_STAGE_02_BEFORE_OCCURRENCE_TRANSPORT"
  have hocc' : Feit.characterInnerProduct (R).character tau.character ≠ 0 := by
    change Feit.characterInnerProduct (R).character chi.realization.character ≠ 0
    rw [Irr.realization_character, ← hind]
    exact hocc
  trace "FEIT_STAGE_03_BEFORE_CANONICAL_COMPONENT"
  have hdata := CommutantIsotypicConclusionR26.exists_constituent_extension
    (R) (C) hcomm phi (cov) (period) tau hocc'
  trace "FEIT_STAGE_04_BEFORE_COMPONENT_UNPACK"
  unfold CommutantIsotypicConclusionR26.ConstituentExtension at hdata
  obtain ⟨e, he, hs, hp, pi, hpi, t, hEirr, hEinl, hgen, hcomponent, hreturn⟩ := hdata
  trace "FEIT_STAGE_05_BEFORE_NAMED_EXTENSION_AND_IMAGE"
  let E := HeckeCommutantIsotypicTransportR25.namedExtension
    (R) (Phi) (C) hcomm phi (cov) (period) tau e he pi t
  trace "FEIT_STAGE_05A_AFTER_NAMED_EXTENSION"
  let Xhat : Irr (Ambient phi) := Irr.ofOrdinary
    { dimension := chi.realization.dimension, representation := E, irreducible := hEirr }
  trace "FEIT_STAGE_05B_AFTER_IRREDUCIBLE_CHARACTER"
  let W := CommutantAmbientImageR28.image
    (R) (Phi) (C) hcomm phi (cov) (period) (Induced) (j) e he
  trace "FEIT_STAGE_06_BEFORE_RESTRICTION_CHARACTER"
  have hchar (g : S) : Xhat (SemidirectProduct.inl g) = chi g := by
    have hEg : E (SemidirectProduct.inl g) = tau g := hEinl g
    exact (congrArg (LinearMap.trace ℂ (Fin chi.realization.dimension → ℂ)) hEg).trans
      (congrFun chi.realization_character g)
  trace "FEIT_STAGE_07_BEFORE_CYCLIC_INVARIANCE"
  have hinv (a : Subgroup.zpowers phi) (g : S) : chi (a.val g) = chi g := by
    have hc : (SemidirectProduct.inl (a.val g) : Ambient phi) =
        SemidirectProduct.inr a * SemidirectProduct.inl g * (SemidirectProduct.inr a)⁻¹ := by
      have h0 := SemidirectProduct.inl_aut (φ := Subgroup.subtype (Subgroup.zpowers phi)) a g
      exact h0.trans (congrArg
        (fun z : Ambient phi => SemidirectProduct.inr a * SemidirectProduct.inl g * z)
        (map_inv (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi) a))
    rw [← hchar, hc, Irr.apply_conj, hchar]
  trace "FEIT_STAGE_08_BEFORE_OUTPUT_CONJUNCTIONS"
  refine ⟨Xhat, W, hchar, hinv, ?_, ?_, ?_⟩
  · intro x
    trace "FEIT_STAGE_09_BEFORE_LITERAL_IMAGE_MEMBERSHIP"
    exact CommutantAmbientImageR28.mem_image_iff
      (R) (Phi) (C) hcomm phi (cov) (period) (Induced) (j) e he tau hp x
  · intro a
    trace "FEIT_STAGE_10_BEFORE_IMAGE_CHARACTER"
    have hw := CommutantAmbientImageR28.image_character
      (R) (Phi) (C) hcomm phi (cov) (period) (Induced) (j) e he a
    have hc := hw.trans (hcomponent a)
    change _ = Feit.characterInnerProduct (R).character chi.realization.character * Xhat a at hc
    rw [Irr.realization_character, ← hind] at hc
    exact hc
  · intro sigma hfixLambda hfixChi
    trace "FEIT_STAGE_11_BEFORE_COEFFICIENT_EXTENSION"
    obtain ⟨gamma, hgamma⟩ := CyclotomicComplexAutomorphismR25.exists_extension sigma
    have hfixRho : ∀ l, gamma (rho.character l) = rho.character l :=
      CyclotomicComplexCharacterCompatibilityR25.fixes_character sigma gamma hgamma (Lambda) hfixLambda
    have hfixTau (g : S) : gamma (tau.character g) = tau.character g := by
      change gamma (chi.realization.character g) = chi.realization.character g
      rw [Irr.realization_character]
      exact CyclotomicComplexCharacterCompatibilityR25.fixes_character sigma gamma hgamma chi hfixChi g
    trace "FEIT_STAGE_12_BEFORE_COEFFICIENT_RESPONSE"
    obtain ⟨nu, A, AC, hXi, hvalue, hnormal, hC, hAll⟩ :=
      CyclicLeviFieldResponseR28.exists_return
        phi P L U hLP hUP hdis hfactor hP hL hU rho hirr Xi hext gamma hfixRho
    trace "FEIT_STAGE_13_BEFORE_CONSTITUENT_RETURN"
    obtain ⟨T, hT, htrace⟩ := hreturn gamma AC hnormal ((line) nu) hC hfixTau
    trace "FEIT_STAGE_14_BEFORE_QUOTIENT_LINE"
    let aq := (line) nu
    let a := aq.comp (quotientEquiv phi).symm.toMonoidHom
    have ha (x : Ambient phi) : a x.right = aq (QuotientGroup.mk' (normal phi) x) := by
      change aq ((quotientEquiv phi).symm x.right) = _
      rw [← quotientEquiv_mk phi x, MulEquiv.symm_apply_apply]
    trace "FEIT_STAGE_15_BEFORE_ORIGINAL_LEVI_CHARACTER"
    have hlower (h : carrier phi L 1) : (sigma ((Lhat).closureValue h) : ℂ) =
        (a (h : Ambient phi).right : ℂ) * (Lhat) h := by
      rw [← CyclotomicComplexCharacterCompatibilityR25.character_value sigma gamma hgamma (Lhat) h,
        ha, CyclicLiftQuotientR14.transportedLine_mk]
      exact CyclicComplexCharacterReturnR20.character_return Xi gamma A
        (fun h => (nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L 1)) h) : ℂ)) hXi h
    trace "FEIT_STAGE_16_BEFORE_FINAL_LINE_CONCLUSIONS"
    refine ⟨a, hlower, ?_, ?_⟩
    · apply (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
        sigma gamma hgamma hAmbient Xhat (a.comp (proj))).mpr
      intro x
      change gamma (E.character x) = (a x.right : ℂ) * E.character x
      rw [ha]
      exact htrace x
    · intro a' ha'
      trace "FEIT_STAGE_17_BEFORE_LINE_UNIQUENESS"
      apply CyclicLeviCharacterLineR28.line_unique phi L hL rho hirr Xi hext a' a
      intro h
      exact (ha' h).symm.trans (hlower h)

#check Feit.CyclicLeviFixedPairStageProbeR28.exists_fixed_pair

end Feit.CyclicLeviFixedPairStageProbeR28

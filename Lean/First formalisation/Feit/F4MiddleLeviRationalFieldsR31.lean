import Feit.F4MiddleLeviRationalFullR31
import Feit.B2ConstituentEnumerationR31
import Feit.RepresentationRangeBaseChangeR19

/-! Rational fields of the SAME five primitive-range constituents. The
full rational action and its comparison identify an actual rational range
whose scalar extension is precisely the range used by the character labels.
The trace calculation derives the field conclusion; no rational simplicity
is inferred by restricting a complex simple module. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.F4MiddleLeviRationalFieldsR31
open Representation ParabolicLeviProjectionR13
open B2RationalSplitModelInputR30 B2SimpleGeneratorSwapR30
open RationalHeckeCornerR2 RepresentationIdempotentCornerR2
open MatrixProductRangeIrreducibilityR2 B2ConstituentEnumerationR31

variable {G : Type*} [Group G] [Fintype G]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] {d : ℕ}
  (rhoQ : Representation ℚ L (Fin d → ℚ))
  (rho : Representation ℂ L (Fin d → ℂ))
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  {Q : ℚ} (h : Input Q)

local notation "RQ" => coind P.subtype (inflate P L U hLP hUP hdis hfactor rhoQ)
local notation "RC" => coind P.subtype (inflate P L U hLP hUP hdis hfactor rho)
local notation "EQ" => CarterCoefficientCommutantBaseChangeR18.comparison
  P L U hLP hUP hdis hfactor rhoQ rho e

/-- The character is the prescribed one attached to the exact complex
primitive range of the SAME full Hecke realization. -/
theorem field_eq_bot
    (Phi : ℂ ⊗[ℚ] Hecke Q ≃ₐ[ℂ] IntertwiningMap RC RC)
    (PhiQ : Hecke Q ≃ₐ[ℚ] IntertwiningMap RQ RQ)
    (hPhi : ∀ x, EQ (1 ⊗ₜ[ℚ] PhiQ x) = Phi (1 ⊗ₜ[ℚ] x))
    (i : Label) (chi : Irr G)
    (hchi : Nonempty (Representation.Equiv chi.realization.representation
      (blockRepresentation RC h Phi i))) : chi.field = ⊥ := by
  let a := RationalMatrixBaseChangeR2.rationalIdempotent Index (split h) i (coordinate i)
  let p : IntertwiningMap RQ RQ := PhiQ a
  let q : IntertwiningMap RC RC :=
    imageIdempotent Index RC (decomposition RC h Phi) i (coordinate i)
  have hp : IsIdempotentElem p :=
    mapped_idempotent PhiQ.toRingEquiv a
      (rationalIdempotent_idempotent Index (split h) i (coordinate i))
  have hq : IsIdempotentElem q :=
    imageIdempotent_idempotent Index RC (decomposition RC h Phi) i (coordinate i)
  have hs : EQ (1 ⊗ₜ[ℚ] p) = q :=
    (hPhi a).trans (matrixIdempotent_eq_rationalImage Index (split h) RC Phi
      i (coordinate i)).symm
  let E := CarterCoefficientComparisonActionR18.representationEquiv
    P L U hLP hUP hdis hfactor rhoQ rho e
  have hmap : E.toLinearEquiv.conj (p.toLinearMap.baseChange ℂ) = q.toLinearMap :=
    (CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap
      P L U hLP hUP hdis hfactor rhoQ rho e p).symm.trans
        (congrArg IntertwiningMap.toLinearMap hs)
  let er := RepresentationRangeBaseChangeR19.literalEquiv RQ RC E p hp q hq hmap
  have hc : Representation.Equiv chi.realization.representation
      (rangeRepresentation RC q) := by
    simpa only [blockRepresentation, q] using hchi.some
  let hc' := hc.trans (RepresentationRangeCarrierR14.rangeRepresentationEquiv RC q)
  let ec := hc'.trans er.symm
  letI : Module.Finite ℚ p.range.toSubmodule :=
    Module.Finite.of_injective p.range.toSubmodule.subtype Subtype.val_injective
  letI : Module.Free ℚ p.range.toSubmodule := by
    change Module.Free ℚ (LinearMap.range p.toLinearMap)
    simpa using! (Module.Free.of_divisionRing
      (K := ℚ) (V := LinearMap.range p.toLinearMap))
  apply le_antisymm ?_ bot_le
  apply characterField_le_iff.mpr
  intro g
  have hv := (congrFun chi.realization_character g).symm.trans
    (congrFun (Representation.char_iso ec) g)
  change chi g = LinearMap.trace ℂ (ℂ ⊗[ℚ] p.range.toSubmodule)
    ((p.range.toRepresentation g).baseChange ℂ) at hv
  have ht : LinearMap.trace ℂ (ℂ ⊗[ℚ] p.range.toSubmodule)
      ((p.range.toRepresentation g).baseChange ℂ) =
      algebraMap ℚ ℂ (LinearMap.trace ℚ p.range.toSubmodule
        (p.range.toRepresentation g)) := by
    simpa using! (LinearMap.trace_baseChange (R := ℚ) (M := p.range.toSubmodule)
      (p.range.toRepresentation g) ℂ)
  rw [hv.trans ht]
  exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _

variable [hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ)]
  (n : Fin 2 → G) (hn : ∀ i, n i ∈ Subgroup.normalizer (L : Set G))
  (hout : ∀ i, n i ∉ P)
  (hinter : ∀ i, U.map (MulAut.conj (n i)⁻¹).toMonoidHom ⊓ P ≤ U)
  (hchar : ∀ i (l : L), rho.character (CarterCoefficientIntertwinerR15.inverseLeviAction L (n i) (hn i) l) =
    rho.character l)

include e hirr hout hinter hchar in
/-- In the original supported situation PhiQ is constructed internally.
Every member of the SAME prescribed five-character family is rational. -/
theorem original_fields_eq_bot
    (Phi : ℂ ⊗[ℚ] Hecke Q ≃ₐ[ℂ] IntertwiningMap RC RC)
    (A : Fin 2 → IntertwiningMap RC RC)
    (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ
      (CoxeterMatrix.B 2) (fun _ => Q) i) = A i)
    (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace P
      (inflate P L U hLP hUP hdis hfactor rho) (n i))
    (hne : ∀ i, A i ≠ 0) (hQ : 1 < Q)
    (hquad : ∀ i, (A i).toLinearMap ^ 2 =
      ((Q : ℂ) - 1) • (A i).toLinearMap + (Q : ℂ) • 1)
    (chars : Label → Irr G)
    (hchars : ∀ i, Nonempty (Representation.Equiv (chars i).realization.representation
      (blockRepresentation RC h Phi i))) : ∀ i, (chars i).field = ⊥ := by
  obtain ⟨PhiQ, hall⟩ := F4MiddleLeviRationalFullR31.exists_original_full_equiv
    P L U hLP hUP hdis hfactor rhoQ rho e Q n hn hout hinter hchar
      Phi A hPhi hA hne hQ hquad
  intro i
  exact field_eq_bot P L U hLP hUP hdis hfactor rhoQ rho e h
    Phi PhiQ hall i (chars i) (hchars i)

end Feit.F4MiddleLeviRationalFieldsR31

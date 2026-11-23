import Feit.B3LinearOriginalSelectedAverageSignR49
import Feit.B3LinearOriginalUpperFieldSpliceR49
import Feit.B3LinearOriginalShapeSourceR48

/-! Bind the actual averaging/base-change calculation to the SAME complex
RawShape signed projector. Shape and matrix rows originate in Q and are
mapped to both coefficient fields. Local operators are literal restrictions;
no selected comparison, sign-conjugation or character/model outcome is an
input. The original source allocation of these rational rows stays explicit. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct BigOperators
namespace Feit.B3LinearOriginalRawShapeSignR49
open Representation RadicalAverageTranslationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46 B3LinearSignProjectorsR46
open B3LinearOriginalAverageWordsR49 B3LinearOriginalSelectedAverageSignR49
open B3LinearOriginalUpperFieldSpliceR49 B3LinearOriginalShapeSourceR48
open HeckeBlockCorrectionR14

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance originalAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance fieldAddCommGroup : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))

local instance fieldEndModule : Module K (Module.End K (fieldSpace B beta hbeta K)) :=
  LinearMap.module (S := K) (R := K) (R₂ := K)
    (M := fieldSpace B beta hbeta K) (M₂ := fieldSpace B beta hbeta K)
    (σ₁₂ := RingHom.id K)
local instance fieldEndSMul : SMul K (Module.End K (fieldSpace B beta hbeta K)) :=
  (fieldEndModule B beta hbeta K).toSMul

variable
  (TK : Fin 3 → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (TC : Fin 3 → IntertwiningMap (original B beta) (original B beta))
  (U : Fin 3 → Subgroup G) (n : Fin 3 → G) (c : Fin 3 → K)
  (hTK : ∀ i (f : fieldSpace B beta hbeta K),
    (TK i f).val = c i • theta (K := K) (U i) (n i) f.val)
  (hTC : ∀ i (f : Space B beta),
    (TC i f).val = algebraMap K ℂ (c i) • theta (K := ℂ) (U i) (n i) f.val)

variable
  (pK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (pC : IntertwiningMap (original B beta) (original B beta))
  (hpK : IsIdempotentElem pK) (hpC : IsIdempotentElem pC)
  (shapeCoeffQ : Fin 6 → ℚ)
  (hpolyK : pK.toLinearMap = ∑ k, @SMul.smul K (Module.End K (fieldSpace B beta hbeta K))
      (fieldEndModule B beta hbeta K).toSMul ((shapeCoeffQ k : ℚ) : K)
      (word (TK 0).toLinearMap (TK 1).toLinearMap k))
  (hpolyC : pC.toLinearMap = ∑ k, algebraMap K ℂ ((shapeCoeffQ k : ℚ) : K) •
    word (TC 0).toLinearMap (TC 1).toLinearMap k)

local instance selectedKAdd : AddCommGroup ↥pK.range.toSubmodule :=
  Submodule.addCommGroup pK.range.toSubmodule
local instance selectedKModule : Module K ↥pK.range.toSubmodule :=
  Submodule.module pK.range.toSubmodule
private def endModule {k V : Type*} [Field k] [AddCommGroup V] [Module k V] :
    Module k (Module.End k V) :=
  LinearMap.module (S := k) (R := k) (R₂ := k) (M := V) (M₂ := V) (σ₁₂ := RingHom.id k)

local instance selectedEndModule : Module K (Module.End K ↥pK.range.toSubmodule) :=
  @endModule K ↥pK.range.toSubmodule (inferInstance : Field K)
    (selectedKAdd B beta hbeta K pK) (selectedKModule B beta hbeta K pK)

local instance selectedCAdd : AddCommGroup ↥pC.range.toSubmodule :=
  Submodule.addCommGroup pC.range.toSubmodule
local instance selectedCModule : Module ℂ ↥pC.range.toSubmodule :=
  Submodule.module pC.range.toSubmodule

local instance selectedRing : Ring (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)),
    (inferInstance : AddCommGroup (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)) with
    intCast := fun z => z • (1 : IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }

variable {nK AC nC TabC : Type*} [Fintype nK] [DecidableEq nK]
  [Ring AC] [Algebra ℂ AC] [Fintype nC] [DecidableEq nC]
  (etaK : Matrix nK nK K →ₐ[K] IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)
  (idxK : nK)
  (aK bK jK : (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)ˣ)
  (shape : Fin 3) (qC : ℂ)
  (S : RawShape (A:=AC) (n:=nC) (Tab:=TabC) pC.range.toRepresentation shape qC)

local notation "alphaK" => (AlgHom.id K
  (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation))
local notation "LK" => (fun k : Fin 3 => ((![aK,bK,jK] k : (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)ˣ) : IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation))
local notation "LC" => (fun k : Fin 3 => S.alpha ((![S.a,S.b,S.j] k : ACˣ) : AC))
local notation "AK" => (fun k : Fin 3 => actingUnit pK.range.toRepresentation alphaK (![aK,bK,jK] k))
local notation "ACu" => (fun k : Fin 3 => actingUnit pC.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k))
local notation "eK" => actionMap pK.range.toRepresentation alphaK
  (etaK (StandardMatrixProductCornerR2.diagonalUnit idxK))
local notation "eC" => actionMap pC.range.toRepresentation S.alpha.toAlgHom
  (S.eta (StandardMatrixProductCornerR2.diagonalUnit S.i))

variable
  (hLK : ∀ k (x : ↥pK.range.toSubmodule), ((fun k : Fin 3 => ((![aK,bK,jK] k : (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)ˣ) : IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)) k x : fieldSpace B beta hbeta K)=TK k x)
  (hLC : ∀ k (x : ↥pC.range.toSubmodule), ((fun k : Fin 3 => S.alpha ((![S.a,S.b,S.j] k : ACˣ) : AC)) k x : Space B beta)=TC k x)
  (matrixCoeffQ : Fin 6 → ℚ)
  (heK : (actionMap pK.range.toRepresentation (AlgHom.id K (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)) (etaK (StandardMatrixProductCornerR2.diagonalUnit idxK)))=∑ k, @SMul.smul K (Module.End K ↥pK.range.toSubmodule)
    (selectedEndModule B beta hbeta K pK).toSMul ((matrixCoeffQ k : ℚ) : K)
    (word ((fun k : Fin 3 => actingUnit pK.range.toRepresentation (AlgHom.id K (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)) (![aK,bK,jK] k)) 0).val ((fun k : Fin 3 => actingUnit pK.range.toRepresentation (AlgHom.id K (IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)) (![aK,bK,jK] k)) 1).val k))
  (heC : (actionMap pC.range.toRepresentation S.alpha.toAlgHom (S.eta (StandardMatrixProductCornerR2.diagonalUnit S.i)))=∑ k, algebraMap K ℂ ((matrixCoeffQ k : ℚ) : K) •
    word ((fun k : Fin 3 => actingUnit pC.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k)) 0).val ((fun k : Fin 3 => actingUnit pC.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k)) 1).val k)
  (sign : Bool) (tK : K) (htK : tK ≠ 0)
  (htC : algebraMap K ℂ tK ≠ 0)
  (ht : algebraMap K ℂ tK=if sign then S.t else -S.t)

include hLK hLC heK heC htC ht in
theorem original_raw_shape_sign_conjugation :
    (selectedComparison B beta hbeta K pK pC hpK hpC
      (original_shape_conjugation B beta hbeta K TK TC U n c hTK hTC pK pC
        (fun k => ((shapeCoeffQ k : ℚ) : K)) hpolyK hpolyC)).toLinearEquiv.conj
      ((originalProjector etaK idxK (normalized (B3LinearCrossedOperatorsR46.corrected aK bK jK) tK htK)).toLinearMap.baseChange ℂ)
        = (S.localProjector sign).toLinearMap := by
  have hs := original_selected_signed_conjugation B beta hbeta K TK TC U n c hTK hTC
    pK pC hpK hpC (fun k => ((shapeCoeffQ k : ℚ) : K)) hpolyK hpolyC
    LK LC hLK hLC AK ACu (fun _ => rfl) (fun _ => rfl)
    eK eC (fun k => ((matrixCoeffQ k : ℚ) : K)) heK heC tK htK htC
  have hfK := acting_projector_formula pK.range.toRepresentation alphaK etaK idxK aK bK jK tK htK
  have hfC := acting_projector_formula pC.range.toRepresentation S.alpha.toAlgHom S.eta S.i
    S.a S.b S.j (algebraMap K ℂ tK) htC
  let E := selectedComparisonOfAverages B beta hbeta K TK TC U n c hTK hTC
    pK pC hpK hpC (fun k => ((shapeCoeffQ k : ℚ) : K)) hpolyK hpolyC
  have hleft := congrArg (fun f : Module.End K ↥pK.range.toSubmodule =>
    E.toLinearEquiv.conj (f.baseChange ℂ)) hfK
  have hnorm : normalized (B3LinearCrossedOperatorsR46.corrected S.a S.b S.j)
      (algebraMap K ℂ tK) htC=S.signedOperator sign := by
    cases sign
    · change algebraMap K ℂ tK = -S.t at ht
      change (algebraMap K ℂ tK)⁻¹ • (B3LinearCrossedOperatorsR46.corrected S.a S.b S.j).val =
        -(S.t⁻¹ • (B3LinearCrossedOperatorsR46.corrected S.a S.b S.j).val)
      rw [ht, inv_neg, neg_smul]
    · change algebraMap K ℂ tK = S.t at ht
      change (algebraMap K ℂ tK)⁻¹ • (B3LinearCrossedOperatorsR46.corrected S.a S.b S.j).val =
        S.t⁻¹ • (B3LinearCrossedOperatorsR46.corrected S.a S.b S.j).val
      rw [ht]
  have hright := congrArg (fun z : AC => actionMap pC.range.toRepresentation S.alpha.toAlgHom
    (originalProjector S.eta S.i z)) hnorm
  exact hleft.trans (hs.trans (hfC.symm.trans hright))

set_option pp.maxSteps 20000 in
#check original_raw_shape_sign_conjugation
end Feit.B3LinearOriginalRawShapeSignR49

import Feit.B3LinearOriginalSelectedModelFieldsR48
import Feit.B3LinearOriginalRationalSignMatchedR48

/-! Exact field of the SAME original global sign character. The rational
averaging operators, rational shape/matrix-unit word dictionaries and coefficient
response are explicit original inputs. The K model is the SAME RawUpperSource
coinduced space and its literal shape/sign ranges; no arbitrary model or trace
comparison is supplied. Both signs are handled by the signed square root. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSignFieldExactR49
open Representation B3LinearOriginalInducedResponseR48
open B3LinearOriginalShapeSourceR48 B3LinearOriginalUpperSourceR48
open B3LinearOriginalRationalSignMatchedR48 B3LinearOriginalGlobalSignRangesR48
open B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46 B3LinearSignProjectorsR46
open B3LinearOriginalFieldModelComparisonR48 HeckeBlockCorrectionR14
open StandardMatrixProductCornerR2 RadicalAverageTranslationR14

def signedScalar (t : ℂ) (sign : Bool) : ℂ := if sign then t else -t

theorem signedScalar_ne_zero (t : ℂ) (ht : t ≠ 0) (sign : Bool) :
    signedScalar t sign ≠ 0 := by cases sign <;> simpa [signedScalar] using ht

theorem normalized_signed {A : Type*} [Ring A] [Algebra ℂ A]
    (C : Aˣ) (t : ℂ) (ht : t ≠ 0) (sign : Bool) :
    normalized C (signedScalar t sign) (signedScalar_ne_zero t ht sign) =
      if sign then normalized C t ht else -normalized C t ht := by
  cases sign
  · change (-t)⁻¹ • C.val = -(t⁻¹ • C.val)
    rw [inv_neg, neg_smul]
  · rfl

variable {G A n Tab AK nK TabK : Type*} [Group G] [Fintype G]
  [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))

local instance wholeSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance wholeSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance wholeCommutantRing : Ring (IntertwiningMap (original B beta) (original B beta)) :=
  fast_instance% { (inferInstance : Semiring (IntertwiningMap (original B beta) (original B beta))),
    (inferInstance : AddCommGroup (IntertwiningMap (original B beta) (original B beta))) with
    intCast := fun z => z • (1 : IntertwiningMap (original B beta) (original B beta)),
    intCast_ofNat := natCast_zsmul _, intCast_negSucc := negSucc_zsmul _ }

variable (p : IntertwiningMap (original B beta) (original B beta)) (hp : IsIdempotentElem p)
local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule :=
  Submodule.module p.range.toSubmodule

variable (shape : Fin 3) (q : ℂ)
  (S : RawShape (A:=A) (n:=n) (Tab:=Tab) p.range.toRepresentation shape q) (sign : Bool)
  (T1 T2 J : (IntertwiningMap (original B beta) (original B beta))ˣ)
  (averaging : Fin 3 → Subgroup G) (rep : Fin 3 → G) (scale : Fin 3 → ℚ)
  (hT1 : ∀ f : Space B beta, (T1.val f).val =
    (scale 0 : ℂ) • theta (K := ℂ) (averaging 0) (rep 0) f.val)
  (hT2 : ∀ f : Space B beta, (T2.val f).val =
    (scale 1 : ℂ) • theta (K := ℂ) (averaging 1) (rep 1) f.val)
  (hJ : ∀ f : Space B beta, (J.val f).val =
    (scale 2 : ℂ) • theta (K := ℂ) (averaging 2) (rep 2) f.val)
  (hpwords : ∃ coeff : Fin 6 → ℚ, p = ∑ k, (coeff k : ℂ) • word T1.val T2.val k)
  (ha : ∀ x : ↥p.range.toSubmodule, (S.alpha S.a.val x : Space B beta) = T1.val (x : Space B beta))
  (hb : ∀ x : ↥p.range.toSubmodule, (S.alpha S.b.val x : Space B beta) = T2.val (x : Space B beta))
  (hj : ∀ x : ↥p.range.toSubmodule, (S.alpha S.j.val x : Space B beta) = J.val (x : Space B beta))
  (he : ∃ coeff : Fin 6 → ℚ, S.eta (diagonalUnit S.i) =
    ∑ k, (coeff k : ℂ) • word (S.a : A) (S.b : A) k)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [Ring AK] [Algebra K AK]
  [Fintype nK] [DecidableEq nK] (hdegree : Module.finrank ℚ K ≤ 2)
  (phi : MulAut G)
  (U : RawUpperSource (A:=AK) (n:=nK) (Tab:=TabK) B beta hbeta K p hp (S.localProjector sign) phi)
  (sigma : ℂ ≃ₐ[ℚ] ℂ) (htsigma : sigma S.t = -S.t)

local instance fieldSpaceAddCommGroup : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldSpaceModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance selectedKAddCommGroup : AddCommGroup ↥U.pK.range.toSubmodule :=
  Submodule.addCommGroup U.pK.range.toSubmodule
local instance selectedKModule : Module K ↥U.pK.range.toSubmodule :=
  Submodule.module U.pK.range.toSubmodule

include hbeta hT1 hT2 hJ hpwords ha hb hj he hdegree U htsigma in
theorem original_sign_field_exact :
    (signCharacter B beta p hp shape q S sign).field = K := by
  classical
  let tC := signedScalar S.t sign
  have htC : tC ≠ 0 := signedScalar_ne_zero S.t S.t_nonzero sign
  have htC2 : tC ^ 2 = S.t ^ 2 := by cases sign <;> simp [tC, signedScalar]
  have htCresponse : sigma tC = -tC := by cases sign <;> simp [tC, signedScalar, htsigma]
  have hproj : S.localProjector sign =
      S.alpha (originalProjector S.eta S.i (normalized (corrected S.a S.b S.j) tC htC)) := by
    change S.alpha (originalProjector S.eta S.i
      (if sign then normalized (corrected S.a S.b S.j) S.t S.t_nonzero
       else -normalized (corrected S.a S.b S.j) S.t S.t_nonzero)) = _
    rw [normalized_signed (corrected S.a S.b S.j) S.t S.t_nonzero sign]
  have hC : ((corrected S.a S.b S.j : Aˣ) : A)^2 = tC^2 • (1 : A) := by
    rw [htC2, S.t_square]
    exact S.corrected_square
  have hcomm := corrected_commutes_matrix S.eta S.a S.b S.j S.braid S.ja S.jb S.words
  have hspan := B3LinearOriginalHLBridgeR46.corrected_span S.eta S.a S.b S.j S.D S.longest S.span
  have hind := B3LinearOriginalHLBridgeR46.corrected_independent
    S.eta S.a S.b S.j S.D S.longest S.independent
  have hinj : Function.Injective (actionMap U.pK.range.toRepresentation U.alpha.toAlgHom) := by
    intro x y h
    apply U.alpha.injective
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun h v
  let fK := U.alpha (originalProjector U.eta U.i
    (normalized (corrected U.a U.b U.j) U.t U.t_nonzero))
  have hfK : IsIdempotentElem fK :=
    (original_projector_primitive U.eta U.i U.shape U.q U.q_nonzero U.a U.b U.j
      U.braid U.ja U.jb U.words (actionMap U.pK.range.toRepresentation U.alpha.toAlgHom)
      hinj U.basis U.labels U.murphy U.J_square U.t U.t_nonzero U.t_square
      U.span U.independent).idempotent.map U.alpha
  have hsign := U.sign.trans (congrArg
    (fun f : IntertwiningMap p.range.toRepresentation p.range.toRepresentation => f.toLinearMap) hproj)
  have hlocal := B3LinearOriginalSelectedModelFieldsR48.original_selected_model_quadratic_field
    B beta hbeta T1 T2 J averaging rep scale hT1 hT2 hJ p hpwords
    S.alpha S.eta S.i S.a S.b S.j ha hb hj he tC htC hC hcomm hspan hind
    K hdegree U.pK U.hpK hp U.hshape fK hfK hsign sigma htCresponse
  have hcharacter : (signCharacter B beta p hp shape q S sign).character =
      (S.localProjector sign).range.toRepresentation.character := by
    funext g
    exact (signCharacter_value B beta p hp shape q S sign g).trans
      (congrFun (originalRange_character (original B beta) p hp (S.localProjector sign)) g).symm
  change characterField (signCharacter B beta p hp shape q S sign).character = K
  rw [hcharacter, hproj]
  exact hlocal

set_option pp.maxSteps 20000 in
#check original_sign_field_exact
end Feit.B3LinearOriginalSignFieldExactR49

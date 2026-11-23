import Feit.B3LinearOriginalSelectedFieldsR48
import Feit.B3LinearOriginalFieldModelComparisonR48

/-! The actual original selected B3 character has exactly its quadratic
field using a constructed K-induced model and its same shape/sign ranges.
There is no arbitrary model or trace-comparison premise. Exact operator
base-change dictionaries identify these literal projectors; the original
Jordan label/census remains a separate application. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Feit.B3LinearOriginalSelectedModelFieldsR48
open Representation B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalSelectedResponseR48
open B3LinearOriginalCoefficientOperatorsR48 B3LinearSignProjectorsR46
open StandardMatrixProductCornerR2 RadicalAverageTranslationR14
open HeckeBlockCorrectionR14 (actionMap)

variable {G A n : Type*} [Group G] [Fintype G] [Ring A] [Algebra ℂ A]
  [Fintype n] [DecidableEq n]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))

local instance wholeSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))

local instance wholeCommutantRing : Ring (IntertwiningMap (original B beta) (original B beta)) :=
  fast_instance% { (inferInstance : Semiring (IntertwiningMap (original B beta) (original B beta))),
    (inferInstance : AddCommGroup (IntertwiningMap (original B beta) (original B beta))) with
    intCast := fun z => z • (1 : IntertwiningMap (original B beta) (original B beta)),
    intCast_ofNat := natCast_zsmul _,
    intCast_negSucc := negSucc_zsmul _ }

variable (T1 T2 J : (IntertwiningMap (original B beta) (original B beta))ˣ)
  (U : Fin 3 → Subgroup G) (rep : Fin 3 → G) (scale : Fin 3 → ℚ)
  (hT1 : ∀ f : Space B beta, (T1.val f).val =
    (scale 0 : ℂ) • theta (K := ℂ) (U 0) (rep 0) f.val)
  (hT2 : ∀ f : Space B beta, (T2.val f).val =
    (scale 1 : ℂ) • theta (K := ℂ) (U 1) (rep 1) f.val)
  (hJ : ∀ f : Space B beta, (J.val f).val =
    (scale 2 : ℂ) • theta (K := ℂ) (U 2) (rep 2) f.val)
  (p : IntertwiningMap (original B beta) (original B beta))

local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule

variable (hpwords : ∃ coeff : Fin 6 → ℚ, p =
    ∑ k, (coeff k : ℂ) • word T1.val T2.val k)
  (alpha : A ≃ₐ[ℂ] IntertwiningMap p.range.toRepresentation p.range.toRepresentation)
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (a b j : Aˣ)
  (ha : ∀ x : ↥p.range.toSubmodule, (alpha a.val x : Space B beta) = T1.val (x : Space B beta))
  (hb : ∀ x : ↥p.range.toSubmodule, (alpha b.val x : Space B beta) = T2.val (x : Space B beta))
  (hj : ∀ x : ↥p.range.toSubmodule, (alpha j.val x : Space B beta) = J.val (x : Space B beta))
  (he : ∃ coeff : Fin 6 → ℚ, eta (diagonalUnit i) =
    ∑ k, (coeff k : ℂ) • word (a : A) (b : A) k)
  (t : ℂ) (ht : t ≠ 0)
  (hC : ((corrected a b j : Aˣ) : A)^2=t^2 • (1 : A))
  (hcomm : ∀ M, Commute (eta M) ((corrected a b j : Aˣ) : A))
  (hspan : ∀ x : A, ∃ M N : Matrix n n ℂ,
    x=eta M+eta N*((corrected a b j : Aˣ) : A))
  (hind : ∀ M N : Matrix n n ℂ,
    eta M+eta N*((corrected a b j : Aˣ) : A)=0 → M=0 ∧ N=0)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hdegree : Module.finrank ℚ K ≤ 2)

local instance fieldSpaceAddCommGroup :
    AddCommGroup (B3LinearOriginalFieldModelComparisonR48.fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype
    (B3LinearOriginalFieldModelComparisonR48.fieldLine B beta hbeta K))
local instance fieldSpaceModule :
    Module K (B3LinearOriginalFieldModelComparisonR48.fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype
    (B3LinearOriginalFieldModelComparisonR48.fieldLine B beta hbeta K))

variable (pK : IntertwiningMap
    (B3LinearOriginalFieldModelComparisonR48.fieldInduction B beta hbeta K)
    (B3LinearOriginalFieldModelComparisonR48.fieldInduction B beta hbeta K))
  (hpK : IsIdempotentElem pK) (hp : IsIdempotentElem p)
  (hshape : (B3LinearOriginalFieldModelComparisonR48.originalComparison B beta hbeta K).toLinearEquiv.conj
    (pK.toLinearMap.baseChange ℂ) = p.toLinearMap)

local instance selectedKAddCommGroup : AddCommGroup ↥pK.range.toSubmodule :=
  Submodule.addCommGroup pK.range.toSubmodule
local instance selectedKModule : Module K ↥pK.range.toSubmodule :=
  Submodule.module pK.range.toSubmodule

variable (fK : IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)
  (hfK : IsIdempotentElem fK)
  (hsign : (B3LinearOriginalFieldModelComparisonR48.selectedComparison
    B beta hbeta K pK p hpK hp hshape).toLinearEquiv.conj
    (fK.toLinearMap.baseChange ℂ) =
    (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).toLinearMap)

local instance signKAddCommGroup : AddCommGroup ↥fK.range.toSubmodule :=
  Submodule.addCommGroup fK.range.toSubmodule
local instance signKModule : Module K ↥fK.range.toSubmodule :=
  Submodule.module fK.range.toSubmodule
local instance signAddCommGroup :
    AddCommGroup ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule :=
  Submodule.addCommGroup _

variable (sigma : ℂ ≃ₐ[ℚ] ℂ) (htsigma : sigma t = -t)

include hbeta hT1 hT2 hJ hpwords ha hb hj he hC hcomm hspan hind hdegree
  hpK hp hshape hfK hsign htsigma in
theorem original_selected_model_quadratic_field :
    characterField (Representation.character (k := ℂ) (G := G)
      (V := ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule)
      (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation) = K := by
  let fC := alpha (originalProjector eta i (normalized (corrected a b j) t ht))
  have hfC : IsIdempotentElem fC :=
    (originalProjector_idempotent eta i _
      (normalized_square_from (corrected a b j) t ht hC)
      (normalized_commutes eta (corrected a b j) t ht hcomm)).map alpha
  have hmodel := B3LinearOriginalFieldModelComparisonR48.original_model_character
    B beta hbeta K pK p hpK hp hshape fK fC hfK hfC hsign
  exact B3LinearOriginalSelectedFieldsR48.original_selected_quadratic_field
    B beta hbeta T1 T2 J U rep scale hT1 hT2 hJ p hpwords
    alpha eta i a b j ha hb hj he t ht hC hcomm hspan hind
    K hdegree fK.range.toRepresentation hmodel sigma htsigma

end Feit.B3LinearOriginalSelectedModelFieldsR48

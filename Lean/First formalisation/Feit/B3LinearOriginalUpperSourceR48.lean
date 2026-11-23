import Feit.B3LinearOriginalGlobalUpperR48
import Feit.B3LinearOriginalShapeSourceR48

/-! The exact coefficient-field source dictionary for one original sign.
The record contains raw K coinduction/shape/HL/Murphy/field-normalizer data
and the two literal operator conjugation dictionaries. It contains no upper
character, trace/model equality, irreducibility or extension conclusion.
The public RawShape application fixes its complex target to the actual local
sign projector and derives that projector's idempotence from the native source.
The original six-family consumer then uses its definition of the global range. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalUpperSourceR48
open Representation B3LinearOriginalProjectorR46 B3LinearSignProjectorsR46
open B3LinearCrossedOperatorsR46 B3LinearOriginalFieldRangesR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalGlobalSignRangesR48 B3LinearOriginalShapeSourceR48
open HeckeBlockCorrectionR14 CyclicAutomorphismAmbient

variable {G A n Tab : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ) [Ring A] [Algebra K A]
  [Fintype n] [DecidableEq n]

local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance fieldSpaceAddCommGroup : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldSpaceModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance selectedKAddCommGroup
    (p : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :
    AddCommGroup ↥p.range.toSubmodule := Submodule.addCommGroup p.range.toSubmodule
local instance selectedKModule
    (p : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :
    Module K ↥p.range.toSubmodule := Submodule.module p.range.toSubmodule

variable (pC : IntertwiningMap (original B beta) (original B beta))
  (hpC : IsIdempotentElem pC)

local instance selectedCAddCommGroup : AddCommGroup ↥pC.range.toSubmodule :=
  Submodule.addCommGroup pC.range.toSubmodule
local instance selectedCModule : Module ℂ ↥pC.range.toSubmodule :=
  Submodule.module pC.range.toSubmodule

variable (fC : IntertwiningMap pC.range.toRepresentation pC.range.toRepresentation)
  (phi : MulAut G)

structure RawUpperSource where
  pK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)
  hpK : IsIdempotentElem pK
  hshape : (originalComparison B beta hbeta K).toLinearEquiv.conj
    (pK.toLinearMap.baseChange ℂ) = pC.toLinearMap
  alpha : A ≃ₐ[K] IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation
  Phi : (Module.End K ↥pK.range.toSubmodule)ˣ
  a : Aˣ
  b : Aˣ
  j : Aˣ
  ha : Commute Phi (actingUnit pK.range.toRepresentation alpha.toAlgHom a)
  hb : Commute Phi (actingUnit pK.range.toRepresentation alpha.toAlgHom b)
  hj : Commute Phi (actingUnit pK.range.toRepresentation alpha.toAlgHom j)
  eta : Matrix n n K →ₐ[K] A
  words : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k
  span : ∀ x : A, ∃ M N : Matrix n n K,
    x = eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A)
  independent : ∀ M N : Matrix n n K,
    eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A) = 0 → M=0 ∧ N=0
  covariance : ∀ g, Phi.val * pK.range.toRepresentation g * Phi.inv = pK.range.toRepresentation (phi g)
  period : Phi ^ orderOf phi = 1
  i : n
  shape : Fin 3
  q : K
  q_nonzero : q ≠ 0
  braid : a*b*a=b*a*b
  ja : j*a=b*j
  jb : j*b=a*j
  basis : Module.Basis Tab K ↥pK.range.toSubmodule
  labels : Tab → Equiv.Perm (Fin 3)
  murphy : ∀ s k, actionMap pK.range.toRepresentation alpha.toAlgHom
      (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
    (@SMul.smul K ↥pK.range.toSubmodule (selectedKModule B beta hbeta K pK).toSMul
      (q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k))) (basis s))
  J_square : (j : A) ^ 2 = q ^ 6 • (1 : A)
  t : K
  t_nonzero : t ≠ 0
  t_square : t ^ 2 = q ^ residualExponent shape
  sign : (selectedComparison B beta hbeta K pK pC hpK hpC hshape).toLinearEquiv.conj
    ((alpha (originalProjector eta i
      (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t t_nonzero))).toLinearMap.baseChange ℂ)
      = fC.toLinearMap

namespace RawUpperSource
variable {B beta hbeta K pC hpC fC phi}
  (U : RawUpperSource (A:=A) (n:=n) (Tab:=Tab) B beta hbeta K pC hpC fC phi)

include U in
theorem exists_upper (hfC : IsIdempotentElem fC) :
    ∃ X : OrdinaryIrreducibleCharacter (Ambient phi), X.field ≤ K ∧
      ∀ g : G, X.character (SemidirectProduct.inl g) =
        (globalProjector (original B beta) pC hpC fC).range.toRepresentation.character g :=
  B3LinearOriginalGlobalUpperR48.exists_original_global_upper
    B beta hbeta K U.pK pC U.hpK hpC U.hshape U.alpha U.Phi U.a U.b U.j
    U.ha U.hb U.hj U.eta U.words U.span U.independent phi U.covariance U.period
    U.i U.shape U.q U.q_nonzero U.braid U.ja U.jb U.basis U.labels U.murphy U.J_square
    U.t U.t_nonzero U.t_square fC hfC U.sign

end RawUpperSource

variable {AC nC TabC : Type*} [Ring AC] [Algebra ℂ AC]
  [Fintype nC] [DecidableEq nC]
  (shapeC : Fin 3) (qC : ℂ)
  (S : RawShape (A:=AC) (n:=nC) (Tab:=TabC) pC.range.toRepresentation shapeC qC)
  (sign : Bool)
  (U : RawUpperSource (A:=A) (n:=n) (Tab:=Tab) B beta hbeta K pC hpC (S.localProjector sign) phi)

include U in
theorem exists_upper_from_shape :
    ∃ X : OrdinaryIrreducibleCharacter (Ambient phi), X.field ≤ K ∧
      ∀ g : G, X.character (SemidirectProduct.inl g) =
        (globalProjector (original B beta) pC hpC (S.localProjector sign)).range.toRepresentation.character g :=
  U.exists_upper (S.local_idempotent sign)

end Feit.B3LinearOriginalUpperSourceR48

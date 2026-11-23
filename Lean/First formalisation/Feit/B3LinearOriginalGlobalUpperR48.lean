import Feit.B3LinearOriginalUpperFromHLR48
import Feit.B3LinearOriginalFieldModelComparisonR48
import Feit.B3LinearOriginalGlobalSignRangesR48

/-! Join the actual K-valued upper from the original HL/Murphy block to
the literal global sign range in the same rationally induced representation.
The original coinduction and two literal idempotent-range base changes derive
the trace identification. No upper extension, model or trace outcome is an
input. The complex local idempotence is the already derived RawShape fact;
the K local idempotence is derived from the same original raw HL dictionary.
The six-family caller identifies this global range by its native definition. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalGlobalUpperR48
open Representation B3LinearOriginalProjectorR46 B3LinearSignProjectorsR46
open B3LinearCrossedOperatorsR46 B3LinearOriginalFieldRangesR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalGlobalSignRangesR48 HeckeBlockCorrectionR14 CyclicAutomorphismAmbient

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

variable (pK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (pC : IntertwiningMap (original B beta) (original B beta))
  (hpK : IsIdempotentElem pK) (hpC : IsIdempotentElem pC)
  (hshape : (originalComparison B beta hbeta K).toLinearEquiv.conj
    (pK.toLinearMap.baseChange ℂ) = pC.toLinearMap)

local instance selectedKAddCommGroup : AddCommGroup ↥pK.range.toSubmodule :=
  Submodule.addCommGroup pK.range.toSubmodule
local instance selectedCAddCommGroup : AddCommGroup ↥pC.range.toSubmodule :=
  Submodule.addCommGroup pC.range.toSubmodule
local instance selectedKModule : Module K ↥pK.range.toSubmodule :=
  Submodule.module pK.range.toSubmodule
local instance selectedCModule : Module ℂ ↥pC.range.toSubmodule :=
  Submodule.module pC.range.toSubmodule

variable (alpha : A ≃ₐ[K] IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)
  (Phi : (Module.End K ↥pK.range.toSubmodule)ˣ) (a b j : Aˣ)
  (ha : Commute Phi (actingUnit pK.range.toRepresentation alpha.toAlgHom a))
  (hb : Commute Phi (actingUnit pK.range.toRepresentation alpha.toAlgHom b))
  (hj : Commute Phi (actingUnit pK.range.toRepresentation alpha.toAlgHom j))
  (eta : Matrix n n K →ₐ[K] A)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K,
    x = eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A))
  (hind : ∀ M N : Matrix n n K,
    eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A) = 0 → M=0 ∧ N=0)
  (phi : MulAut G)
  (hcov : ∀ g, Phi.val * pK.range.toRepresentation g * Phi.inv = pK.range.toRepresentation (phi g))
  (hpow : Phi ^ orderOf phi = 1)
  (i : n) (shape : Fin 3) (q : K) (hq : q ≠ 0)
  (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
  (basis : Module.Basis Tab K ↥pK.range.toSubmodule) (labels : Tab → Equiv.Perm (Fin 3))
  (hMurphy : ∀ s k, actionMap pK.range.toRepresentation alpha.toAlgHom
      (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
    (@SMul.smul K ↥pK.range.toSubmodule (selectedKModule B beta hbeta K pK).toSMul
      (q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k))) (basis s)))
  (hJ : (j : A) ^ 2 = q ^ 6 • (1 : A))
  (t : K) (ht : t ≠ 0) (htq : t ^ 2 = q ^ residualExponent shape)
  (fC : IntertwiningMap pC.range.toRepresentation pC.range.toRepresentation)
  (hfC : IsIdempotentElem fC)
  (hsign : (selectedComparison B beta hbeta K pK pC hpK hpC hshape).toLinearEquiv.conj
    ((alpha (originalProjector eta i
      (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht))).toLinearMap.baseChange ℂ)
      = fC.toLinearMap)

local instance signCAddCommGroup : AddCommGroup ↥fC.range.toSubmodule :=
  Submodule.addCommGroup fC.range.toSubmodule
local instance signCModule : Module ℂ ↥fC.range.toSubmodule :=
  Submodule.module fC.range.toSubmodule
local instance signKAddCommGroup : AddCommGroup
    ↥(alpha (originalProjector eta i
      (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht))).range.toSubmodule :=
  Submodule.addCommGroup _
local instance signKModule : Module K
    ↥(alpha (originalProjector eta i
      (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht))).range.toSubmodule :=
  Submodule.module _

include hpK hpC hshape ha hb hj hwords hspan hind hcov hpow hq hbraid hja hjb
  hMurphy hJ htq hfC hsign in
theorem exists_original_global_upper :
    ∃ X : OrdinaryIrreducibleCharacter (Ambient phi), X.field ≤ K ∧
      ∀ g : G, X.character (SemidirectProduct.inl g) =
        (globalProjector (original B beta) pC hpC fC).range.toRepresentation.character g := by
  letI : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hinj : Function.Injective (actionMap pK.range.toRepresentation alpha.toAlgHom) := by
    intro x y h
    apply alpha.injective
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun h v
  let fK := alpha (originalProjector eta i
    (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht))
  have hfK : IsIdempotentElem fK :=
    (original_projector_primitive eta i shape q hq a b j hbraid hja hjb hwords
      (actionMap pK.range.toRepresentation alpha.toAlgHom) hinj
      basis labels hMurphy hJ t ht htq hspan hind).idempotent.map alpha
  obtain ⟨X, hXfield, hX⟩ := B3LinearOriginalUpperFromHLR48.exists_original_upper
    K pK.range.toRepresentation alpha Phi a b j ha hb hj eta hwords hspan hind
    phi hcov hpow i shape q hq hbraid hja hjb basis labels hMurphy hJ t ht htq
  refine ⟨X, hXfield, ?_⟩
  intro g
  calc
    X.character (SemidirectProduct.inl g) =
        (IntegralReduction.baseChange (k := ℂ) fK.range.toRepresentation).character g := hX g
    _ = fC.range.toRepresentation.character g :=
      (original_model_character B beta hbeta K pK pC hpK hpC hshape fK fC hfK hfC hsign g).symm
    _ = (globalProjector (original B beta) pC hpC fC).range.toRepresentation.character g :=
      congrFun (originalRange_character (original B beta) pC hpC fC) g

end Feit.B3LinearOriginalGlobalUpperR48

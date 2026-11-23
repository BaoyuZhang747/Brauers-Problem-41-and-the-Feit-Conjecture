import Feit.B3LinearOriginalSelectedDiagonalR50
import Feit.B3OriginalNormalizerCommutantR50
import Feit.B3LinearOriginalSixStabilizersR48

/-! Construct ActorSource on the SAME original selected shape. Both actors
are literal inverse pullbacks of the inducing line. Original subgroup and
representative dictionaries yield the three operator responses, and actual
normalizer conjugation supplies the full commutant automorphism. There is no
field/diagonal operator response or character-stabilizer outcome input. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalActorProducerR50
open Representation B3LinearOriginalInducedResponseR48
open B3LinearOriginalSelectedDiagonalR50 B3LinearOriginalProjectorR46
open B3LinearOriginalShapeSourceR48 B3LinearOriginalSixStabilizersR48
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)
open HeckeBlockCorrectionR14 B3OriginalNormalizerCommutantR50

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ) (actor : Bool → MulAut G)
  (hB : ∀ e, B.map (actor e).toMonoidHom=B)
  (hline : ∀ e (b : B), beta (subgroupEquiv (actor e) B B (hB e) b)=beta b)
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalEndModule : Module ℂ (Module.End ℂ (Space B beta)) :=
  LinearMap.module (S:=ℂ) (R:=ℂ) (R₂:=ℂ)
    (M:=Space B beta) (M₂:=Space B beta) (σ₁₂:=RingHom.id ℂ)
local instance originalEndSMul : SMul ℂ (Module.End ℂ (Space B beta)) :=
  (originalEndModule B beta).toSMul

variable (T : Fin 3 → IntertwiningMap (original B beta) (original B beta))
  (U : Fin 3 → Subgroup G) (n : Fin 3 → G) (c : Fin 3 → ℂ)
  (b : Bool → Fin 3 → B)
  (hT : ∀ k (f : Space B beta), (T k f).val=c k • theta (K:=ℂ) (U k) (n k) f.val)
  (hU : ∀ e k, (U k).map (actor e).toMonoidHom=U k)
  (hn : ∀ e k, actor e (n k)=n k*(b e k : G))
  (hbeta : ∀ e k, (beta (b e k)⁻¹ : ℂ)=if e=true ∧ k=2 then -1 else 1)
  (p : IntertwiningMap (original B beta) (original B beta))
local instance selectedAdd : AddCommGroup ↥p.range.toSubmodule := Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule := Submodule.module p.range.toSubmodule
variable (coeff : Fin 6 → ℂ)
  (hpexpr : p.toLinearMap=∑ k, @SMul.smul ℂ (Module.End ℂ (Space B beta))
    (originalEndModule B beta).toSMul (coeff k) (word (T 0).toLinearMap (T 1).toLinearMap k))

include hbeta in
private theorem simple_correction (e : Bool) (k : Fin 2) :
    (beta (b e (Fin.castSucc k))⁻¹ : ℂ)=1 := by
  fin_cases k
  · simpa using hbeta e (0 : Fin 3)
  · simpa using hbeta e (1 : Fin 3)

private def selectedActor (e : Bool) : (Module.End ℂ ↥p.range.toSubmodule)ˣ :=
  selectedDiagonal B beta (actor e) (hB e) (hline e)
    (fun k => T (Fin.castSucc k)) (fun k => U (Fin.castSucc k))
    (fun k => n (Fin.castSucc k)) (fun k => c (Fin.castSucc k))
    (fun k => b e (Fin.castSucc k)) (fun k => hT (Fin.castSucc k))
    (fun k => hU e (Fin.castSucc k)) (fun k => hn e (Fin.castSucc k))
    (simple_correction B beta b hbeta e) p coeff hpexpr

local notation "Q" => selectedActor B beta actor hB hline T U n c b hT hU hn hbeta p coeff hpexpr

private theorem actor_covariance (e : Bool) (g : G) :
    (Q e).val*p.range.toRepresentation g*(Q e).inv=p.range.toRepresentation (actor e g) :=
  selected_covariance B beta (actor e) (hB e) (hline e)
    (fun k => T (Fin.castSucc k)) (fun k => U (Fin.castSucc k))
    (fun k => n (Fin.castSucc k)) (fun k => c (Fin.castSucc k))
    (fun k => b e (Fin.castSucc k)) (fun k => hT (Fin.castSucc k))
    (fun k => hU e (Fin.castSucc k)) (fun k => hn e (Fin.castSucc k))
    (simple_correction B beta b hbeta e) p coeff hpexpr g

variable {A N Tab : Type*} [Ring A] [Algebra ℂ A] [Fintype N] [DecidableEq N]
  {shape : Fin 3} {q : ℂ}
  (S : RawShape (A:=A) (n:=N) (Tab:=Tab) p.range.toRepresentation shape q)
  (hlocal : ∀ (k : Fin 3) (x : ↥p.range.toSubmodule),
    ((actingUnit p.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k)).val x : Space B beta)=T k x)

include hlocal in
private theorem actor_generator (e : Bool) (k : Fin 3) :
    (Q e).val*(actingUnit p.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k)).val*(Q e).inv=
      (if e=true ∧ k=2 then (-1:ℂ) else 1) •
        (actingUnit p.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k)).val := by
  have hh := selected_operator_conjugation B beta (actor e) (hB e) (hline e)
    (fun k => T (Fin.castSucc k)) (fun k => U (Fin.castSucc k))
    (fun k => n (Fin.castSucc k)) (fun k => c (Fin.castSucc k))
    (fun k => b e (Fin.castSucc k)) (fun k => hT (Fin.castSucc k))
    (fun k => hU e (Fin.castSucc k)) (fun k => hn e (Fin.castSucc k))
    (simple_correction B beta b hbeta e) p coeff hpexpr
    (actingUnit p.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k))
    (T k) (U k) (n k) (c k) (b e k) (hT k) (hU e k) (hn e k) (hlocal k)
  simpa only [selectedActor,hbeta e k] using hh

include hB hline hT hU hn hbeta hpexpr hlocal in
def originalActorSource : ActorSource S (actor false) (actor true) := by
  let E := LinearMap.GeneralLinearGroup.toLinearEquiv (Q true)
  have hE : ∀ g x, E (p.range.toRepresentation g x)=p.range.toRepresentation (actor true g) (E x) := by
    intro g x
    have hc := congrArg (fun L : Module.End ℂ ↥p.range.toSubmodule => L*(Q true).val)
      (actor_covariance B beta actor hB hline T U n c b hT hU hn hbeta p coeff hpexpr true g)
    have hm : (Q true).val*p.range.toRepresentation g=
        p.range.toRepresentation (actor true g)*(Q true).val := by
      simpa only [mul_assoc,Units.inv_val,mul_one] using hc
    exact LinearMap.congr_fun hm x
  let d := S.alpha.trans
    ((normalizerEquiv p.range.toRepresentation (actor true) E hE).trans S.alpha.symm)
  have hd (a : A) : (Q true).val*(S.alpha a).toLinearMap*(Q true).inv=
      (S.alpha (d a)).toLinearMap := by
    change _=(S.alpha (S.alpha.symm
      (normalizerEquiv p.range.toRepresentation (actor true) E hE (S.alpha a)))).toLinearMap
    rw [S.alpha.apply_symm_apply]
    exact (normalizerEquiv_toLinearMap p.range.toRepresentation (actor true) E hE (S.alpha a)).symm
  have hg (e : Bool) (k : Fin 3) :=
    actor_generator B beta actor hB hline T U n c b hT hU hn hbeta p coeff hpexpr S hlocal e k
  have hfix (k : Fin 3) : Commute (Q false)
      (actingUnit p.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k)) := by
    apply Units.ext
    have hc := congrArg (fun L : Module.End ℂ ↥p.range.toSubmodule => L*(Q false).val) (hg false k)
    simpa only [Bool.false_eq_true,false_and,ite_false,one_smul,Units.val_mul,mul_assoc,Units.inv_val,mul_one] using hc
  refine {
    «Phi» := Q false
    «PhiA» := ?_
    «PhiB» := ?_
    «PhiJ» := ?_
    «PhiCov» := actor_covariance B beta actor hB hline T U n c b hT hU hn hbeta p coeff hpexpr false
    «delta» := d
    «D» := Q true
    «DeltaCov» := actor_covariance B beta actor hB hline T U n c b hT hU hn hbeta p coeff hpexpr true
    «DeltaConj» := hd
    «da» := ?_
    «db» := ?_
    «dj» := ?_ }
  · simpa using hfix 0
  · simpa using hfix 1
  · simpa using hfix 2
  · apply S.alpha.injective
    apply IntertwiningMap.ext
    rw [←hd]
    change (Q true).val*(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.a).val*
      (Q true).inv=(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.a).val
    simpa using hg true 0
  · apply S.alpha.injective
    apply IntertwiningMap.ext
    rw [←hd]
    change (Q true).val*(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.b).val*
      (Q true).inv=(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.b).val
    simpa using hg true 1
  · apply S.alpha.injective
    apply IntertwiningMap.ext
    rw [←hd,map_neg]
    change (Q true).val*(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.j).val*
      (Q true).inv=-(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.j).val
    have hJ : (Q true).val*(actingUnit p.range.toRepresentation S.alpha.toAlgHom S.j).val*
        (Q true).inv=(-1:ℂ) • (actingUnit p.range.toRepresentation S.alpha.toAlgHom S.j).val := by
      simpa using hg true 2
    exact hJ.trans (neg_one_smul ℂ
      (actingUnit p.range.toRepresentation S.alpha.toAlgHom S.j).val)

set_option pp.maxSteps 20000 in
#check originalActorSource
end Feit.B3LinearOriginalActorProducerR50

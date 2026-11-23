import Feit.B3LinearOriginalDiagonalAveragesR50
import Feit.B3LinearOriginalProjectorR46
import Feit.HeckeBlockRangeCorrectionR14

/-! The same original diagonal pullback on the literal selected shape.
The two simple averages have trivial inducing-line correction, hence fix the
six-word shape polynomial. Restricting the resulting unit gives its actual
covariance and the signed response of each literal restricted operator. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalSelectedDiagonalR50
open Representation B3LinearOriginalInducedResponseR48
open B3LinearOriginalDiagonalAveragesR50 B3LinearOriginalProjectorR46
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)
open HeckeBlockRangeCorrectionR14

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ) (delta : MulAut G)
  (hB : B.map delta.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv delta B B hB b)=beta b)
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalEndModule : Module ℂ (Module.End ℂ (Space B beta)) :=
  LinearMap.module (S:=ℂ) (R:=ℂ) (R₂:=ℂ)
    (M:=Space B beta) (M₂:=Space B beta) (σ₁₂:=RingHom.id ℂ)
local instance originalEndSMul : SMul ℂ (Module.End ℂ (Space B beta)) :=
  (originalEndModule B beta).toSMul
local notation "R" => original B beta
local notation "D" => diagonalUnit B beta delta hB hline

variable (T : Fin 2 → IntertwiningMap (original B beta) (original B beta))
  (U : Fin 2 → Subgroup G) (n : Fin 2 → G) (c : Fin 2 → ℂ) (b : Fin 2 → B)
  (hT : ∀ k (f : Space B beta), (T k f).val=c k • theta (K:=ℂ) (U k) (n k) f.val)
  (hU : ∀ k, (U k).map delta.toMonoidHom=U k)
  (hn : ∀ k, delta (n k)=n k*(b k : G))
  (hbeta : ∀ k, (beta (b k)⁻¹ : ℂ)=1)
  (p : IntertwiningMap (original B beta) (original B beta))
local instance selectedAdd : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule :=
  Submodule.module p.range.toSubmodule
variable (coeff : Fin 6 → ℂ)
  (hpexpr : p.toLinearMap=∑ k, @SMul.smul ℂ (Module.End ℂ (Space B beta))
    (originalEndModule B beta).toSMul (coeff k)
    (word (T 0).toLinearMap (T 1).toLinearMap k))

include hT hU hn hbeta hpexpr in
theorem original_shape_commutes : Commute (D).val p.toLinearMap := by
  have hs (k : Fin 2) : Commute (D).val (T k).toLinearMap := by
    have hh := original_average_response B beta delta hB hline
      (T k) (U k) (n k) (c k) (b k) (hT k) (hU k) (hn k)
    change (D).val*(T k).toLinearMap=(T k).toLinearMap*(D).val
    simpa only [hbeta k,one_smul] using hh
  have hw (k : Fin 6) : Commute (D).val (word (T 0).toLinearMap (T 1).toLinearMap k) := by
    fin_cases k
    · exact Commute.one_right _
    · exact hs 0
    · exact hs 1
    · exact (hs 0).mul_right (hs 1)
    · exact (hs 1).mul_right (hs 0)
    · exact ((hs 0).mul_right (hs 1)).mul_right (hs 0)
  rw [hpexpr]
  exact Commute.sum_right Finset.univ _ _ (fun k _ => (hw k).smul_right (coeff k))

def selectedDiagonal : (Module.End ℂ ↥p.range.toSubmodule)ˣ :=
  rangeUnit p.toLinearMap D
    (original_shape_commutes B beta delta hB hline T U n c b hT hU hn hbeta p coeff hpexpr)
local notation "DP" => selectedDiagonal B beta delta hB hline T U n c b hT hU hn hbeta p coeff hpexpr

theorem selected_value (x : ↥p.range.toSubmodule) :
    ((DP).val x : Space B beta)=(D).val x := rfl

theorem selected_covariance (g : G) :
    (DP).val*p.range.toRepresentation g*(DP).inv=p.range.toRepresentation (delta g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (D).val (R g ((D).inv (x : Space B beta)))=R (delta g) (x : Space B beta)
  exact LinearMap.congr_fun (diagonal_covariance B beta delta hB hline g) x

/-- The local response is derived from the same whole average and its literal restriction. -/
theorem selected_operator_response
    (A : (Module.End ℂ ↥p.range.toSubmodule)ˣ)
    (A0 : IntertwiningMap R R) (UA : Subgroup G) (nA : G) (cA : ℂ) (bA : B)
    (hA0 : ∀ (f : Space B beta), (A0 f).val=cA • theta (K:=ℂ) UA nA f.val)
    (hUA : UA.map delta.toMonoidHom=UA) (hnA : delta nA=nA*(bA:G))
    (hA : ∀ x : ↥p.range.toSubmodule, (A.val x : Space B beta)=A0 x) :
    (DP).val*A.val=(beta bA⁻¹ : ℂ) • (A.val*(DP).val) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (D).val (A.val x : Space B beta)=
    (beta bA⁻¹ : ℂ) • (A.val ((DP).val x) : Space B beta)
  rw [hA,hA]
  exact LinearMap.congr_fun
    (original_average_response B beta delta hB hline A0 UA nA cA bA hA0 hUA hnA) x

theorem selected_operator_conjugation
    (A : (Module.End ℂ ↥p.range.toSubmodule)ˣ)
    (A0 : IntertwiningMap R R) (UA : Subgroup G) (nA : G) (cA : ℂ) (bA : B)
    (hA0 : ∀ (f : Space B beta), (A0 f).val=cA • theta (K:=ℂ) UA nA f.val)
    (hUA : UA.map delta.toMonoidHom=UA) (hnA : delta nA=nA*(bA:G))
    (hA : ∀ x : ↥p.range.toSubmodule, (A.val x : Space B beta)=A0 x) :
    (DP).val*A.val*(DP).inv=(beta bA⁻¹ : ℂ) • A.val := by
  rw [selected_operator_response B beta delta hB hline T U n c b hT hU hn hbeta p coeff hpexpr
    A A0 UA nA cA bA hA0 hUA hnA hA,smul_mul_assoc,mul_assoc,Units.val_inv,mul_one]

set_option pp.maxSteps 20000 in
#check selected_covariance
set_option pp.maxSteps 20000 in
#check selected_operator_conjugation
end Feit.B3LinearOriginalSelectedDiagonalR50

import Feit.B3LinearOriginalInducedResponseR48
import Feit.CoinducedCoefficientTransportR13
import Feit.RadicalAverageTransportR14
import Feit.CarterRepresentativeChangeR14

/-! Literal original diagonal response. The ordinary inverse pullback is
constructed from the Borel and inducing-line dictionary. The representative
change delta(n)=n*p and beta(p^-1) derive the averaging response, including
the sign of J; no operator-conjugation or character-stabilizer outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalDiagonalAveragesR50
open Representation B3LinearOriginalInducedResponseR48
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalSemilinearReturnR13 (transport)
open RadicalAverageTranslationR14 (theta)

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ) (delta : MulAut G)
  (hB : B.map delta.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv delta B B hB b)=beta b)
local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

include hline in
theorem original_line_fixed (b : B) :
    linearCharacterRepresentation beta (subgroupEquiv delta B B hB b)=
      linearCharacterRepresentation beta b := by
  apply LinearMap.ext
  intro v
  funext i
  change (beta (subgroupEquiv delta B B hB b) : ℂ)*v i=(beta b : ℂ)*v i
  rw [hline]

def diagonalEquiv : Space B beta ≃ₗ[ℂ] Space B beta :=
  (CoinducedCoefficientTransportR13.equiv delta B B hB
    (linearCharacterRepresentation beta) (linearCharacterRepresentation beta)
    (LinearEquiv.refl ℂ _)
    (fun b v => by simpa only [LinearEquiv.refl_apply,
      original_line_fixed B beta delta hB hline]
      using (rfl : linearCharacterRepresentation beta b v=
        linearCharacterRepresentation beta b v))).toLinearEquiv

def diagonalUnit : (Module.End ℂ (Space B beta))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (diagonalEquiv B beta delta hB hline)

theorem diagonal_raw_value (f : Space B beta) :
    ((diagonalUnit B beta delta hB hline).val f).val=
      transport delta (1 : Module.End ℂ (Fin 1 → ℂ)) f.val := rfl

theorem diagonal_right (g : G) (f : Space B beta) :
    (diagonalUnit B beta delta hB hline).val (original B beta g f)=
      original B beta (delta g) ((diagonalUnit B beta delta hB hline).val f) := by
  apply Subtype.ext
  funext x
  change f.val (delta.symm x*g)=f.val (delta.symm (x*delta g))
  rw [map_mul,delta.symm_apply_apply]

theorem diagonal_covariance (g : G) :
    (diagonalUnit B beta delta hB hline).val * original B beta g *
      (diagonalUnit B beta delta hB hline).inv=original B beta (delta g) := by
  apply LinearMap.ext
  intro f
  change (diagonalUnit B beta delta hB hline).val
    (original B beta g ((diagonalUnit B beta delta hB hline).inv f))=_
  rw [diagonal_right]
  have hi := congrArg (fun T : Module.End ℂ (Space B beta) => T f)
    (diagonalUnit B beta delta hB hline).val_inv
  exact congrArg (original B beta (delta g)) hi

include hline in
theorem original_average_response
    (T : IntertwiningMap (original B beta) (original B beta))
    (U : Subgroup G) (n : G) (c : ℂ) (p : B)
    (hT : ∀ f : Space B beta, (T f).val=c • theta (K:=ℂ) U n f.val)
    (hU : U.map delta.toMonoidHom=U) (hn : delta n=n*(p : G)) :
    (diagonalUnit B beta delta hB hline).val*T.toLinearMap=
      (beta p⁻¹ : ℂ) • (T.toLinearMap*(diagonalUnit B beta delta hB hline).val) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change transport delta (1 : Module.End ℂ (Fin 1 → ℂ)) (T f).val=
    (beta p⁻¹ : ℂ) • (T ((diagonalUnit B beta delta hB hline).val f)).val
  rw [hT,hT,map_smul]
  have hh := LinearMap.congr_fun
    (RadicalAverageTransportR14.transport_theta delta
      (1 : Module.End ℂ (Fin 1 → ℂ)) U n) f.val
  rw [hU,hn] at hh
  change transport delta (1 : Module.End ℂ (Fin 1 → ℂ)) (theta (K:=ℂ) U n f.val)=
    theta (K:=ℂ) U (n*(p:G)) ((diagonalUnit B beta delta hB hline).val f).val at hh
  rw [hh]
  funext x k
  have hp := congrFun (CarterRepresentativeChangeR14.theta_right_source B
    (linearCharacterRepresentation beta) U n p
    ((diagonalUnit B beta delta hB hline).val f) x) k
  change theta (K:=ℂ) U (n*(p:G))
      ((diagonalUnit B beta delta hB hline).val f).val x k=
    (beta p⁻¹ : ℂ)*theta (K:=ℂ) U n
      ((diagonalUnit B beta delta hB hline).val f).val x k at hp
  change c*theta (K:=ℂ) U (n*(p:G))
      ((diagonalUnit B beta delta hB hline).val f).val x k=
    (beta p⁻¹ : ℂ)*(c*theta (K:=ℂ) U n
      ((diagonalUnit B beta delta hB hline).val f).val x k)
  rw [hp]
  ring

include hline in
theorem original_average_conjugation
    (T : IntertwiningMap (original B beta) (original B beta))
    (U : Subgroup G) (n : G) (c : ℂ) (p : B)
    (hT : ∀ f : Space B beta, (T f).val=c • theta (K:=ℂ) U n f.val)
    (hU : U.map delta.toMonoidHom=U) (hn : delta n=n*(p : G)) :
    (diagonalUnit B beta delta hB hline).val*T.toLinearMap*
      (diagonalUnit B beta delta hB hline).inv=(beta p⁻¹ : ℂ) • T.toLinearMap := by
  rw [original_average_response B beta delta hB hline T U n c p hT hU hn,
    smul_mul_assoc,mul_assoc,Units.val_inv,mul_one]

set_option pp.maxSteps 20000 in
#check original_average_response
set_option pp.maxSteps 20000 in
#check original_average_conjugation
end Feit.B3LinearOriginalDiagonalAveragesR50

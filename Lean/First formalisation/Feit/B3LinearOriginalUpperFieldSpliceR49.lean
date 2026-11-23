import Feit.B3LinearOriginalSelectedFieldR49
import Feit.B3LinearOriginalBlockSelectionR49

/-! Small typed connections used by the original RawUpperSource assembly.
The field unit is the actual selected prime-field pullback. Commutation is
proved from the same whole averaging formula and literal local restriction.
The last identity only sends the same signed projector through its action
map; it makes no new model, field, irreducibility or extension assumption.
The application retains the rational origin of shape and matrix coefficients.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalUpperFieldSpliceR49
open Representation HeckeBlockCorrectionR14
open B3LinearOriginalFieldModelComparisonR48 B3LinearOriginalSelectedFieldR49
open B3LinearOriginalProjectorR46 B3LinearSignProjectorsR46
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

section OriginalField
variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ) (phi : MulAut G)
  (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b)=beta b)
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldEndModule : Module K (Module.End K (fieldSpace B beta hbeta K)) :=
  LinearMap.module (S := K) (R := K) (R₂ := K)
    (M := fieldSpace B beta hbeta K) (M₂ := fieldSpace B beta hbeta K)
    (σ₁₂ := RingHom.id K)
local notation "R" => fieldInduction B beta hbeta K
variable (T : Fin 2 → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) (U : Fin 2 → Subgroup G)
  (n : Fin 2 → G) (c : Fin 2 → K)
  (hT : ∀ k f, (T k f).val=c k • theta (K := K) (U k) (n k) f.val)
  (hU : ∀ k, (U k).map phi.toMonoidHom=U k) (hn : ∀ k, phi (n k)=n k)
variable (p : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
local instance selectedAdd : AddCommGroup ↥p.range.toSubmodule := Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module K ↥p.range.toSubmodule := Submodule.module p.range.toSubmodule
variable (coeff : Fin 6 → K)
  (hpexpr : p.toLinearMap=∑ k, @SMul.smul K (Module.End K (fieldSpace B beta hbeta K))
    (fieldEndModule B beta hbeta K).toSMul (coeff k)
    (word (T 0).toLinearMap (T 1).toLinearMap k))
local notation "Phi" => selectedField B beta hbeta K phi hB hline T U n c hT hU hn p coeff hpexpr
local notation "Rp" => p.range.toRepresentation

/-- Apply with A = selectedJ and hA = selectedJ_apply. The identity algebra
map is the exact alpha used by the original selected-commutant constructor. -/
theorem identity_acting_average_commutes
    (A : (IntertwiningMap Rp Rp)ˣ) (A0 : IntertwiningMap R R)
    (UA : Subgroup G) (nA : G) (cA : K)
    (hA0 : ∀ f, (A0 f).val=cA • theta (K := K) UA nA f.val)
    (hUA : UA.map phi.toMonoidHom=UA) (hnA : phi nA=nA)
    (hA : ∀ x : ↥p.range.toSubmodule, ((A : IntertwiningMap Rp Rp) x : fieldSpace B beta hbeta K)=A0 x) :
    Commute Phi (actingUnit Rp (AlgHom.id K (IntertwiningMap Rp Rp)) A) := by
  exact selected_operator_commutes B beta hbeta K phi hB hline T U n c hT hU hn p coeff hpexpr
    (actingUnit Rp (AlgHom.id K (IntertwiningMap Rp Rp)) A)
    A0 UA nA cA hA0 hUA hnA (by
      intro x
      change ((A : IntertwiningMap Rp Rp) x : fieldSpace B beta hbeta K)=A0 x
      exact hA x)
end OriginalField

section SignedAction
variable {K G V A n : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] [Ring A] [Algebra K A]
  [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A →ₐ[K] IntertwiningMap rho rho)
  (eta : Matrix n n K →ₐ[K] A) (i : n) (a b j : Aˣ) (t : K) (ht : t ≠ 0)

/-- The same algebraic signed idempotent, viewed on its literal carrier. -/
theorem acting_projector_formula :
    actionMap rho alpha
      (originalProjector eta i (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht)) =
    projector (K := K) (actionMap rho alpha (eta (StandardMatrixProductCornerR2.diagonalUnit i)))
      (normalized (B3LinearCrossedOperatorsR46.corrected
        (actingUnit rho alpha a) (actingUnit rho alpha b) (actingUnit rho alpha j)) t ht) := by
  have hu : Units.map (actionMap rho alpha).toMonoidHom
      (B3LinearCrossedOperatorsR46.corrected a b j) =
      B3LinearCrossedOperatorsR46.corrected
        (actingUnit rho alpha a) (actingUnit rho alpha b) (actingUnit rho alpha j) := by
    simp only [B3LinearCrossedOperatorsR46.corrected, B3LinearCrossedOperatorsR46.longest,
      map_inv, map_mul, actingUnit]
  have hc := congrArg (fun u : (Module.End K V)ˣ => u.val) hu
  change actionMap rho alpha (B3LinearCrossedOperatorsR46.corrected a b j : Aˣ).val =
    (B3LinearCrossedOperatorsR46.corrected
      (actingUnit rho alpha a) (actingUnit rho alpha b) (actingUnit rho alpha j)).val at hc
  change actionMap rho alpha
      ((2 : K)⁻¹ • (eta (StandardMatrixProductCornerR2.diagonalUnit i) +
        eta (StandardMatrixProductCornerR2.diagonalUnit i) *
          (t⁻¹ • (B3LinearCrossedOperatorsR46.corrected a b j : Aˣ).val))) =
    (2 : K)⁻¹ • (actionMap rho alpha (eta (StandardMatrixProductCornerR2.diagonalUnit i)) +
      actionMap rho alpha (eta (StandardMatrixProductCornerR2.diagonalUnit i)) *
        (t⁻¹ • (B3LinearCrossedOperatorsR46.corrected
          (actingUnit rho alpha a) (actingUnit rho alpha b) (actingUnit rho alpha j)).val))
  rw [map_smul, map_add, map_mul, map_smul, hc]
end SignedAction

set_option pp.maxSteps 20000 in
#check identity_acting_average_commutes
set_option pp.maxSteps 20000 in
#check acting_projector_formula
end Feit.B3LinearOriginalUpperFieldSpliceR49

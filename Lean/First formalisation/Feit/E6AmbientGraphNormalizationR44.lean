import Feit.E6AmbientTensorGraphR44

/-! The scalar-removal step of E6 Step 2 is made on the full ambient
endomorphism algebra. Actual supported generator lines and two-cell
independence, together with the presentation's quadratic relations, force
coefficient one. These conclusions feed the full tensor graph-inner theorem
and central-block stability. Independence is never imposed on a selected
simple component. Original support-line and basis identification remain
precise geometric inputs. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E6AmbientGraphNormalizationR44
open scoped TensorProduct
open CoxeterHeckePresentationR2 TypeA5FullTwistProductR43
open Representation HeckeBlockCorrectionR14 E6A5ComponentGenerationR44

private theorem evaluated_quadratic {K A I : Type*} [Field K] [Ring A] [Algebra K A]
    (M : CoxeterMatrix I) (r : I → K)
    (H : CoxeterHeckePresentationR2.Algebra K M r →ₐ[K] A) (i : I) :
    H (generator K M r i) * H (generator K M r i) =
      (r i - 1) • H (generator K M r i) + r i • (1 : A) := by
  have h : generator K M r i * generator K M r i =
      (r i - 1) • generator K M r i + r i •
        (1 : CoxeterHeckePresentationR2.Algebra K M r) := by
    simpa only [Algebra.smul_def, map_sub, map_one, mul_one] using generator_sq K M r i
  simpa only [map_mul, map_add, map_smul, map_one] using congrArg H h

private theorem supported_conjugation {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (Gamma : (Module.End K V)ˣ)
    (S T : Module.End K V) (r : K)
    (hind : LinearIndependent K ![T, (1 : Module.End K V)])
    (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hs : S * S = (r - 1) • S + r • (1 : Module.End K V))
    (ht : T * T = (r - 1) • T + r • (1 : Module.End K V))
    (hline : ∃ c : K, Gamma.val * S * Gamma.inv = c • T) :
    Gamma.val * S * Gamma.inv = T := by
  let F : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Gamma).conjAlgEquiv K).toAlgHom
  change F S = T
  exact HeckeTwoCellScalarR16.transported_eq (K := K) (A := Module.End K V)
    F S T hind r hr hr1 hs ht hline

variable {K G V A : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A →ₐ[K] IntertwiningMap rho rho) (q p : K)
  (hq : q ≠ 0) (hq1 : q ≠ 1) (hp : p ≠ 0) (hp1 : p ≠ 1)
  (E : TypeA K 6 q ⊗[K] TypeA K 2 p →ₐ[K] A)
  (Gamma : (Module.End K V)ˣ)


variable (hindL : ∀ i : Fin 5, LinearIndependent K ![((actionMap rho alpha).comp (left E)) (simple q i), (1 : Module.End K V)])
  (hindR : LinearIndependent K ![((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0), (1 : Module.End K V)])
  (hlineL : ∀ i : Fin 5, ∃ c : K,
    Gamma.val * ((actionMap rho alpha).comp (left E)) (simple q i) * Gamma.inv = c • ((actionMap rho alpha).comp (left E)) (simple q i.rev))
  (hlineR : ∃ c : K, Gamma.val * ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0) * Gamma.inv = c • ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0))

include hq hq1 hindL hlineL in
set_option maxHeartbeats 800000 in
theorem left_exact (i : Fin 5) :
    Gamma.val * ((actionMap rho alpha).comp (left E)) (simple q i) * Gamma.inv = ((actionMap rho alpha).comp (left E)) (simple q i.rev) := by
  have hs : ((actionMap rho alpha).comp (left E)) (simple q i) * ((actionMap rho alpha).comp (left E)) (simple q i) =
      (q - 1) • ((actionMap rho alpha).comp (left E)) (simple q i) + q • (1 : Module.End K V) := by
    simpa only [TypeA5FullTwistProductR43.simple] using
      (evaluated_quadratic (K := K) (A := Module.End K V)
        (CoxeterMatrix.A 5) (fun _ => q) ((actionMap rho alpha).comp (left E)) i)
  have ht : ((actionMap rho alpha).comp (left E)) (simple q i.rev) * ((actionMap rho alpha).comp (left E)) (simple q i.rev) =
      (q - 1) • ((actionMap rho alpha).comp (left E)) (simple q i.rev) + q • (1 : Module.End K V) := by
    simpa only [TypeA5FullTwistProductR43.simple] using
      (evaluated_quadratic (K := K) (A := Module.End K V)
        (CoxeterMatrix.A 5) (fun _ => q) ((actionMap rho alpha).comp (left E)) i.rev)
  refine supported_conjugation (K := K) (V := V)
    Gamma (((actionMap rho alpha).comp (left E)) (simple q i)) (((actionMap rho alpha).comp (left E)) (simple q i.rev)) q ?_ hq hq1 hs ht ?_
  · change LinearIndependent K ![((actionMap rho alpha).comp (left E)) (simple q i.rev), (1 : Module.End K V)]
    exact hindL i.rev
  · exact hlineL i

include hp hp1 hindR hlineR in
set_option maxHeartbeats 800000 in
theorem right_exact : Gamma.val * ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0) * Gamma.inv = ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0) := by
  have ht : ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0) * ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = (p - 1) • ((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0) + p • (1 : Module.End K V) := by
    exact evaluated_quadratic (K := K) (A := Module.End K V)
      (CoxeterMatrix.A 1) (fun _ => p) ((actionMap rho alpha).comp (right E)) 0
  refine supported_conjugation (K := K) (V := V) Gamma (((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0)) (((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0)) p ?_ hp hp1 ht ht ?_
  · change LinearIndependent K ![((actionMap rho alpha).comp (right E)) (generator K (CoxeterMatrix.A 1) (fun _ => p) 0), (1 : Module.End K V)]
    exact hindR
  · exact hlineR

variable (hE : Function.Surjective E)
include hq1 hp hp1 hindL hindR hlineL hlineR hE in
/-- The full ambient graph inner action now follows from support-line data. -/
theorem inner_action (a : A) :
    Gamma.val * actionMap rho alpha a * Gamma.inv =
      (actingUnit rho alpha (E6AmbientTensorGraphR44.longestUnit q hq p E)).val *
        actionMap rho alpha a *
      (actingUnit rho alpha (E6AmbientTensorGraphR44.longestUnit q hq p E)).inv :=
  E6AmbientTensorGraphR44.inner_action q hq rho alpha p E hE Gamma
    (left_exact rho alpha q p hq hq1 E Gamma hindL hlineL)
    (right_exact rho alpha q p hp hp1 E Gamma hindR hlineR) a

include hq hq1 hp hp1 hindL hindR hlineL hlineR hE in
/-- Central isotypic projectors are fixed before choosing a component. -/
theorem central_commute (z : A) (hz : ∀ a : A, Commute z a) :
    Commute Gamma.val (actionMap rho alpha z) :=
  E6AmbientTensorGraphR44.central_commute q hq rho alpha p E hE Gamma
    (left_exact rho alpha q p hq hq1 E Gamma hindL hlineL)
    (right_exact rho alpha q p hp hp1 E Gamma hindR hlineR) z hz

end Feit.E6AmbientGraphNormalizationR44

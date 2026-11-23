import Feit.FiniteFunctionHermitianAverageR25

/-! Adjunction for the literal canonical-source theta operator. The source
equivalence preserves the prescribed form, and its square is the actual
left-covariance matrix of the lift square. These hypotheses concern the source;
no adjoint, Hecke scalar, raw norm, or comparison of averaged forms is supplied. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CanonicalSourceThetaAdjunctionR28
open FiniteFunctionHermitianAverageR25 RadicalAverageTranslationR14

variable {G D V : Type*} [Group G] [Fintype G] [Fintype D]
  [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (F : D → V →ₗ[ℂ] (Fin d → ℂ))

private theorem theta_linear (U : Subgroup G) (m : G)
    (S : V →ₗ[ℂ] V) (f : G → V) (x : G) :
    S (theta (K := ℂ) U m f x) =
      theta (K := ℂ) U m (fun y => S (f y)) x := by
  rw [theta_apply, theta_apply, map_smul, map_sum]

private theorem source_adjoint (S : V ≃ₗ[ℂ] V)
    (hS : ∀ v w, valuePair F (S v) (S w) = valuePair F v w)
    (f g : G → V) :
    finitePair F (fun x => S (f x)) g =
      finitePair F f (fun x => S.symm (g x)) := by
  unfold finitePair
  apply Finset.sum_congr rfl
  intro x _
  simpa only [S.apply_symm_apply] using hS (f x) (S.symm (g x))

private theorem theta_inverse_square (U : Subgroup G) (m : G)
    (S : V ≃ₗ[ℂ] V) (g : G → V)
    (hsquare : ∀ x, g ((m * m) * x) = S (S (g x))) (x : G) :
    theta (K := ℂ) U m⁻¹ g x = S (S (theta (K := ℂ) U m g x)) := by
  rw [theta_apply, theta_apply, map_smul, map_smul, map_sum, map_sum]
  apply congrArg (fun v : V => (Nat.card U : ℂ)⁻¹ • v)
  apply Finset.sum_congr rfl
  intro u _
  rw [inv_inv]
  have hm : m * (u : G) * x = (m * m) * (m⁻¹ * (u : G) * x) := by group
  rw [hm, hsquare]

/-- Source unitarity and exact lift-square covariance give adjunction on the
same finite-sum form. The lift itself need not have square one. -/
theorem source_theta_adjoint (U : Subgroup G) (m : G)
    (S : V ≃ₗ[ℂ] V)
    (hS : ∀ v w, valuePair F (S v) (S w) = valuePair F v w)
    (f g : G → V)
    (hf : ∀ u : U, ∀ x, f ((u : G) * x) = f x)
    (hg : ∀ u : U, ∀ x, g ((u : G) * x) = g x)
    (hsquare : ∀ x, g ((m * m) * x) = S (S (g x))) :
    finitePair F (fun x => S (theta (K := ℂ) U m f x)) g =
      finitePair F f (fun x => S (theta (K := ℂ) U m g x)) := by
  have hginv : ∀ u : U, ∀ x,
      S.symm (g ((u : G) * x)) = S.symm (g x) := by
    intro u x
    rw [hg]
  calc
    _ = finitePair F (theta (K := ℂ) U m f) (fun x => S.symm (g x)) :=
      source_adjoint F S hS _ g
    _ = finitePair F f (theta (K := ℂ) U m⁻¹ (fun x => S.symm (g x))) :=
      theta_adjoint_of_invariant F U m f _ hf hginv
    _ = _ := by
      apply congrArg (finitePair F f)
      funext x
      exact (theta_linear U m⁻¹ S.symm.toLinearMap g x).symm.trans
        ((congrArg S.symm (theta_inverse_square U m S g hsquare x)).trans
          (S.symm_apply_apply _))

/-- Real canonical wall scaling preserves this same-form adjunction. -/
theorem real_scaled_source_theta_adjoint (U : Subgroup G) (m : G)
    (S : V ≃ₗ[ℂ] V)
    (hS : ∀ v w, valuePair F (S v) (S w) = valuePair F v w)
    (alpha : ℝ) (f g : G → V)
    (hf : ∀ u : U, ∀ x, f ((u : G) * x) = f x)
    (hg : ∀ u : U, ∀ x, g ((u : G) * x) = g x)
    (hsquare : ∀ x, g ((m * m) * x) = S (S (g x))) :
    finitePair F ((alpha : ℂ) • (fun x => S (theta (K := ℂ) U m f x))) g =
      finitePair F f ((alpha : ℂ) • (fun x => S (theta (K := ℂ) U m g x))) := by
  rw [finitePair_smul_left, finitePair_smul_right]
  rw [Complex.conj_ofReal, source_theta_adjoint F U m S hS f g hf hg hsquare]

end Feit.CanonicalSourceThetaAdjunctionR28

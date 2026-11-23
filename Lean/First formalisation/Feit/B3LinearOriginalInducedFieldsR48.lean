import Feit.B3LinearOriginalInducedResponseR48
import Feit.B3LinearOriginalCoefficientOperatorsR48
import Feit.B3LinearOriginalCoefficientFieldsR48

/-! The original rational-beta induced space gives the exact B3 quadratic
character field. Literal rational HL averages construct the coefficient
response on T1,T2,J; a rational word expression gives the same matrix unit.
Their corrected operator and the sign-character exchange are derived.
The same original field-model identity supplies the upper bound. No abstract
semilinear response, projector exchange, nonrationality or field conclusion
is a source premise. The Jordan six-character identification and the actual
lower construction remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Feit.B3LinearOriginalInducedFieldsR48
open Representation B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalCoefficientOperatorsR48
open B3LinearSignProjectorsR46 StandardMatrixProductCornerR2 RadicalAverageTranslationR14
open HeckeBlockCorrectionR14 (actionMap)

variable {G A n : Type*} [Group G] [Fintype G] [Ring A] [Algebra ℂ A]
  [Fintype n] [DecidableEq n]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (alpha : A ≃ₐ[ℂ] IntertwiningMap (original B beta) (original B beta))
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (a b j : Aˣ)
  (U : Fin 3 → Subgroup G) (rep : Fin 3 → G) (scale : Fin 3 → ℚ)
  (ha : ∀ f : Space B beta, (alpha (a : A) f).val =
    (scale 0 : ℂ) • theta (K := ℂ) (U 0) (rep 0) f.val)
  (hb : ∀ f : Space B beta, (alpha (b : A) f).val =
    (scale 1 : ℂ) • theta (K := ℂ) (U 1) (rep 1) f.val)
  (hj : ∀ f : Space B beta, (alpha (j : A) f).val =
    (scale 2 : ℂ) • theta (K := ℂ) (U 2) (rep 2) f.val)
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
  {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (model : Representation K G W)
  (hmodel : ∀ g : G, Representation.character (k := ℂ) (G := G)
    (V := ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule)
    (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation g =
    (IntegralReduction.baseChange (O := K) (k := ℂ) model).character g)
  (sigma : ℂ ≃ₐ[ℚ] ℂ) (htsigma : sigma t = -t)

local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv

include hbeta ha hb hj he hC hcomm hspan hind hdegree hmodel htsigma in
theorem original_induced_quadratic_field :
    characterField (Representation.character (k := ℂ) (G := G)
      (V := ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule)
      (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation) = K := by
  let S := response B beta hbeta sigma
  have hA : ∀ x, S (actionMap (original B beta) alpha.toAlgHom (a : A) x) =
      actionMap (original B beta) alpha.toAlgHom (a : A) (S x) :=
    rational_average_fixed B beta hbeta sigma (alpha (a : A)) (U 0) (rep 0) (scale 0) ha
  have hB : ∀ x, S (actionMap (original B beta) alpha.toAlgHom (b : A) x) =
      actionMap (original B beta) alpha.toAlgHom (b : A) (S x) :=
    rational_average_fixed B beta hbeta sigma (alpha (b : A)) (U 1) (rep 1) (scale 1) hb
  have hJ : ∀ x, S (actionMap (original B beta) alpha.toAlgHom (j : A) x) =
      actionMap (original B beta) alpha.toAlgHom (j : A) (S x) :=
    rational_average_fixed B beta hbeta sigma (alpha (j : A)) (U 2) (rep 2) (scale 2) hj
  have hE := original_rational_matrix_unit_fixed (original B beta) alpha.toAlgHom
    sigma S.toLinearMap a b hA hB (eta (diagonalUnit i)) he
  have hCorrected := original_corrected_fixed (original B beta) alpha.toAlgHom
    sigma S.toLinearMap a b j hA hB hJ
  exact B3LinearOriginalCoefficientFieldsR48.original_quadratic_field_exact
    (original B beta) alpha eta i (corrected a b j) t ht hC hcomm hspan hind
    K model hmodel hdegree sigma S hE hCorrected htsigma
    (response_right B beta hbeta sigma)

end Feit.B3LinearOriginalInducedFieldsR48

import Feit.B3LinearOriginalCoefficientActionR47
import Feit.B3LinearDistinctCharactersR46
import Feit.IntegralReduction

/-! Exact coefficient fields of the literal original B3 sign ranges.
The original matrix-unit and corrected-operator dictionary identifies the
same projectors used by the stabilizer proof. Their distinct characters are
derived from that dictionary, rather than supplied. An actual model over
the named field supplies the upper bound by trace base change. In the
quadratic case the original coefficient response supplies the lower bound.
The rational descent/model identification remains a precise source input;
this file does not reconstruct Howlett--Lehrer or assert the Jordan census. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalCoefficientFieldsR48
open Representation B3LinearSignProjectorsR46 B3LinearOriginalProjectorR46
open B3LinearOriginalCoefficientActionR47 StandardMatrixProductCornerR2

variable {A G V n : Type*} [Ring A] [Algebra ℂ A] [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype n] [DecidableEq n]
  (rho : Representation ℂ G V) (alpha : A ≃ₐ[ℂ] IntertwiningMap rho rho)
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (C : Aˣ) (t : ℂ) (ht : t ≠ 0)

theorem original_projector_eq :
    alpha (originalProjector eta i (normalized C t ht)) =
      signProjector rho (alpha (eta (diagonalUnit i))) (alpha C.val) t := by
  simp only [originalProjector, projector, normalized,
    E6FullTwistNormalizationR43.normalizedUnit, signProjector,
    map_smul, map_add, map_mul]

theorem original_negative_projector_eq :
    alpha (originalProjector eta i (-normalized C t ht)) =
      signProjector rho (alpha (eta (diagonalUnit i))) (alpha C.val) (-t) := by
  simp only [originalProjector, projector, normalized,
    E6FullTwistNormalizationR43.normalizedUnit, signProjector,
    map_smul, map_add, map_mul, map_neg, inv_neg, neg_smul]

variable (hC : C.val ^ 2 = t ^ 2 • (1 : A))
  (hcomm : ∀ M, Commute (eta M) C.val)
  (hspan : ∀ x : A, ∃ M N : Matrix n n ℂ, x=eta M+eta N*C.val)
  (hind : ∀ M N : Matrix n n ℂ, eta M+eta N*C.val=0 → M=0 ∧ N=0)

include ht hC hcomm hspan hind in
theorem actual_sign_characters_distinct :
    (signProjector rho (alpha (eta (diagonalUnit i))) (alpha C.val) (-t)).range.toRepresentation.character ≠
      (signProjector rho (alpha (eta (diagonalUnit i))) (alpha C.val) t).range.toRepresentation.character := by
  rw [←original_projector_eq rho alpha eta i C t ht,
    ←original_negative_projector_eq rho alpha eta i C t ht]
  exact B3LinearDistinctCharactersR46.original_sign_characters_distinct rho alpha eta i
    (normalized C t ht) (normalized_square_from C t ht hC)
    (normalized_commutes eta C t ht hcomm) (normalized_span eta C t ht hspan)
    (normalized_independent eta C t ht hind)

variable (K : IntermediateField ℚ ℂ) {W : Type*}
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (model : Representation K G W)
  (hmodel : ∀ g, (alpha (originalProjector eta i (normalized C t ht))).range.toRepresentation.character g =
    (IntegralReduction.baseChange (O := K) (k := ℂ) model).character g)

include hmodel in
theorem original_model_field_le :
    characterField (alpha (originalProjector eta i (normalized C t ht))).range.toRepresentation.character ≤ K := by
  apply characterField_le_iff.mpr
  intro g
  rw [hmodel]
  have hh : (IntegralReduction.baseChange (O := K) (k := ℂ) model).character g =
      algebraMap K ℂ (model.character g) := LinearMap.trace_baseChange (model g) ℂ
  rw [hh]
  exact (model.character g).property

theorem original_rational_field_exact
    {WQ : Type*} [AddCommGroup WQ] [Module ℚ WQ] [FiniteDimensional ℚ WQ]
    (modelQ : Representation ℚ G WQ)
    (hmodelQ : ∀ g, (alpha (originalProjector eta i (normalized C t ht))).range.toRepresentation.character g =
      (IntegralReduction.baseChange (O := ℚ) (k := ℂ) modelQ).character g) :
    characterField (alpha (originalProjector eta i (normalized C t ht))).range.toRepresentation.character = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply characterField_le_iff.mpr
  intro g
  rw [hmodelQ]
  have hh : (IntegralReduction.baseChange (O := ℚ) (k := ℂ) modelQ).character g =
      algebraMap ℚ ℂ (modelQ.character g) := LinearMap.trace_baseChange (modelQ g) ℂ
  rw [hh]
  exact IntermediateField.algebraMap_mem _ _

variable [FiniteDimensional ℚ K] (hdegree : Module.finrank ℚ K ≤ 2)
  (sigma : ℂ ≃ₐ[ℚ] ℂ)
local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv
variable (S : V ≃ₛₗ[sigma.toRingEquiv.toRingHom] V)
  (he : ∀ x, S (alpha (eta (diagonalUnit i)) x)=alpha (eta (diagonalUnit i)) (S x))
  (hcorrected : ∀ x, S (alpha C.val x)=alpha C.val (S x))
  (htsigma : sigma t = -t)
  (hrho : ∀ g x, S (rho g x)=rho g (S x))

include hC hcomm hspan hind hmodel hdegree he hcorrected htsigma hrho in
theorem original_quadratic_field_exact :
    characterField (alpha (originalProjector eta i (normalized C t ht))).range.toRepresentation.character = K := by
  have hupper := original_model_field_le rho alpha eta i C t ht K model hmodel
  rw [original_projector_eq rho alpha eta i C t ht] at hupper ⊢
  exact original_sign_field_exact rho (alpha (eta (diagonalUnit i))) (alpha C.val) t
    sigma S he hcorrected htsigma hrho
    (actual_sign_characters_distinct rho alpha eta i C t ht hC hcomm hspan hind)
    K hupper hdegree

end Feit.B3LinearOriginalCoefficientFieldsR48

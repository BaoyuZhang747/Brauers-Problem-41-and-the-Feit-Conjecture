import Feit.ConductorWidthUnitaryKappaSpace
import Feit.ConductorWidthSympOuterRep
import Feit.ConductorWidthProjectorOperator

/-! The prescribed outer operator on the SAME actual quadratic central
component. Its square is one and its covariance is the original SU3 graph
automorphism, so it supplies a genuine binary-semidirect extension. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthUnitaryHeisenberg
open IsotypicStabilizerTraceR2 ConductorWidthProjectorOperator
variable (q : ℕ) [Fact q.Prime]

theorem graphGeneral_scalarHom (z : normOne q) :
    graphGeneral q (scalarHom q z) = scalarHom q z⁻¹ := by
  have hn : frob q (z.val : QuadraticField q) * (z.val : QuadraticField q) = 1 :=
    (CenteredUnitaryScalarCentralizerR3.mem_normOneUnits
      (ZMod q) (QuadraticField q) (quadratic_degree q) z.val).mp z.property
  have hz : frob q (z.val : QuadraticField q) = (z.val : QuadraticField q)⁻¹ := by
    apply mul_right_cancel₀ (Units.ne_zero z.val)
    rw [hn, inv_mul_cancel₀ (Units.ne_zero z.val)]
  apply Subtype.ext
  apply Units.ext
  change (Matrix.scalar (Fin 3) (z.val : QuadraticField q)).map (frob q) =
    Matrix.scalar (Fin 3) ((z⁻¹).val : QuadraticField q)
  ext i j
  simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, hz, (Fact.out : q.Prime).ne_zero]

theorem unitarySymp_negation :
    unitarySymp q (scalarHom q (normOneNegation q)) = symplecticNegation q := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change operator q (scalar q (normOneNegation q)) v = -v
  rw [operator_scalar]
  exact neg_one_smul (QuadraticField q) v

theorem outerWeilOperator_inverts_scalars (hq : Admissible q) (z : (scalarHom q).range) :
    (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) *
      sympWeilRestriction q hq z.val =
      sympWeilRestriction q hq z⁻¹.val * outerWeilOperator q hq := by
  obtain ⟨w, hw⟩ := z.property
  have he := outerWeilOperator_graph q hq (scalarHom q w)
  rw [graphGeneral_scalarHom, map_inv, hw] at he
  exact he

def kappaOperator (hq : Admissible q) : Module.End ℂ (kappaSpace q hq) :=
  restricted (sympWeilRestriction q hq) (scalarHom q).range (kappaImageIrr q hq)
    (outerWeilOperator q hq) (outerWeilOperator_inverts_scalars q hq) (kappaImageIrr_inverse q hq)

theorem kappaOperator_apply (hq : Admissible q) (v : kappaSpace q hq) :
    (kappaOperator q hq v).val = (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) v.val := rfl

theorem kappaOperator_square (hq : Admissible q) : kappaOperator q hq * kappaOperator q hq = 1 := by
  apply restricted_square
  intro v
  have hs := LinearMap.congr_fun (outerWeilOperator_square q hq) v.val
  have hn := kappaSpace_scalar q hq (normOneNegation q) v
  rw [centralQuadratic_negation, Units.val_one, one_smul] at hn
  have he : sympWeilRestriction q hq (scalarHom q (normOneNegation q)) = -actualParity q hq := by
    change sympWeilRepresentation q hq (unitarySymp q (scalarHom q (normOneNegation q))) = _
    rw [unitarySymp_negation, sympWeilRepresentation_negation]
  rw [he] at hn
  exact hs.trans hn

theorem kappaOperator_graph (hq : Admissible q) (g : SU3 q) :
    kappaOperator q hq * kappaRepresentation q hq g =
      kappaRepresentation q hq (graphInvolution q g) * kappaOperator q hq := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact LinearMap.congr_fun (outerWeilOperator_special_graph q hq g) v.val

end Feit.ConductorWidthWeil

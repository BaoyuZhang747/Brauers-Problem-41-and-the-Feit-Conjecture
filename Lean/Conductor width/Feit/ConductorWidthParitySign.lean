import Feit.ConductorWidthSympNorm
import Feit.ConductorWidthParityAction
import Feit.ConductorWidthInvolutionDet
import Feit.ConductorWidthUnitaryGauss

/-! The canonical full-symplectic representation sends vector negation
to minus the trace-one parity operator at the manuscript parameters.
This sign is derived from the actual determinant and normalization. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary CyclicIrreducibleExtension InvariantCharacterIntertwiners
variable (q : ℕ) [Fact q.Prime]

theorem actualParity_determinant (hq : Admissible q) :
    LinearMap.det (actualParity q hq) = -1 := by
  let S := LinearMap.range (plusProjection (actualParity q hq))
  have hr := plusProjection_rank (actualParity q hq) (actualParity_square q hq)
    (actualParity_trace q hq)
  have hquot := Submodule.finrank_quotient_add_finrank S
  rw [representation_space_dimension] at hr hquot
  have hm : q ^ 3 % 4 = 3 := by rw [Nat.pow_mod, admissible_mod_four q hq]
  have ho : Odd (Module.finrank ℂ (RepresentationSpace q hq ⧸ S)) := by
    rw [Nat.odd_iff]
    change 2 * Module.finrank ℂ S = q ^ 3 + 1 at hr
    omega
  rw [determinant_involution _ (actualParity_square q hq)]
  exact ho.neg_one_pow

theorem plusUnit_actualParity (hq : Admissible q) :
    plusUnit (actualParity q hq) (actualParity_square q hq) (actualParityUnit q hq)
      (Commute.refl _) = 1 := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (mem_plusProjection_range (actualParity q hq) (actualParity_square q hq) v.val).mp v.property

theorem actualParity_ratio (hq : Admissible q) :
    parityRatio (actualParity q hq) (actualParity_square q hq) (actualParityUnit q hq)
      (Commute.refl _) = (-1 : ℂˣ) := by
  apply Units.ext
  simp only [parityRatio, plusUnit_actualParity, map_one, one_pow, one_div,
    Units.val_inv_eq_inv_val, determinant_coe]
  change (LinearMap.det (actualParity q hq))⁻¹ = (-1 : ℂ)
  rw [actualParity_determinant]
  norm_num

theorem parityNormalized_congr {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (J : Module.End ℂ V) (hJ : J * J = 1)
    (u v : (Module.End ℂ V)ˣ) (hu : Commute J (u : Module.End ℂ V))
    (hv : Commute J (v : Module.End ℂ V)) (he : u = v) :
    ParityNormalized J hJ u hu ↔ ParityNormalized J hJ v hv := by
  subst v
  rfl

theorem sympWeilRepresentation_negation (hq : Admissible q) :
    sympWeilRepresentation q hq (symplecticNegation q) = -actualParity q hq := by
  letI : Nonempty (Fin (heisenbergCharacter q hq).realization.dimension) :=
    ⟨⟨0, (heisenbergCharacter q hq).realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (heisenbergRepresentation q hq) :=
    (heisenbergCharacter q hq).realization.irreducible
  let u := (sympWeilRepresentation q hq).asGroupHom (symplecticNegation q)
  obtain ⟨c, he⟩ := action_implementers_scalar (heisenbergRepresentation q hq) (sympAction q)
    (representation_implements _ _ (sympWeilRepresentation q hq)
      (sympWeilRepresentation_covariance q hq) (symplecticNegation q))
    (actualParity_implements_negation q hq)
  have hn := (parityNormalized_congr (actualParity q hq) (actualParity_square q hq)
    u (scalarUnit c * actualParityUnit q hq) (sympWeilRepresentation_commute q hq _)
    (commute_scalar_mul _ c _ (Commute.refl _)) he).mp
      (sympWeilRepresentation_normalized q hq _)
  have hr := parityRatio_scalar (actualParity q hq) (actualParity_square q hq)
    (actualParity_trace q hq) c (actualParityUnit q hq) (Commute.refl _)
  rw [hn, actualParity_ratio] at hr
  have hc : c = -1 := by
    have hh := congrArg (fun z : ℂˣ => z * (-1)) hr
    simpa only [one_mul, mul_assoc, neg_mul_neg, mul_one] using hh.symm
  have hh := congrArg Units.val he
  simp only [hc, Units.val_mul, scalarUnit_coe, Units.val_neg, Units.val_one,
    smul_mul_assoc, one_mul] at hh
  change sympWeilRepresentation q hq (symplecticNegation q) =
    (-1 : ℂ) • actualParity q hq at hh
  exact hh.trans (neg_one_smul ℂ (actualParity q hq))

end Feit.ConductorWidthWeil

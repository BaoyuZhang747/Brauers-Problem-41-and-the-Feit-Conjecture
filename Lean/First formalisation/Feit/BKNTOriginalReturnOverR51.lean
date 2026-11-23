import Feit.BKNTOriginalNormalRepresentationR51
import Feit.BKNTOriginalIntertwinerDescentR51

/-! Descend the literal original BKNT intertwiner, retaining the SAME cochain.
Normal representations and their absolute irreducibility are constructed from
the associated system. The inverse implementer accounts for the convention
T * sigma(P) = c * P * T; no coefficient automorphism is extended to C. -/
noncomputable section
set_option Elab.async false
namespace Feit.BKNTOriginalReturnOverR51
open ProjectiveMatrixDuality BKNT BKNTOrdinaryInertiaR51
  BKNTOriginalNormalRepresentationR51

theorem matrix_return_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (P Q T : (Matrix ι ι K)ˣ) (c : Kˣ) :
    ((T : Matrix ι ι K) * (Q : Matrix ι ι K) =
      (c : K) • (P : Matrix ι ι K) * (T : Matrix ι ι K)) ↔
      Q = scalar c * MulAut.conj T⁻¹ P := by
  constructor
  · intro h
    have hu : T * Q = scalar c * P * T := by
      apply Units.ext
      simpa only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul] using h
    calc
      Q = T⁻¹ * (T * Q) := by rw [inv_mul_cancel_left]
      _ = T⁻¹ * (scalar c * P * T) := congrArg (fun M => T⁻¹ * M) hu
      _ = (T⁻¹ * scalar c) * P * T := by simp only [mul_assoc]
      _ = (scalar c * T⁻¹) * P * T := by rw [← (scalar_commute c T⁻¹).eq]
      _ = scalar c * MulAut.conj T⁻¹ P := by
        simp only [MulAut.conj_apply, inv_inv, mul_assoc]
  · intro h
    have hu : T * Q = scalar c * P * T := by
      calc
        T * Q = T * (scalar c * MulAut.conj T⁻¹ P) := congrArg (fun M => T * M) h
        _ = scalar c * (T * MulAut.conj T⁻¹ P) := by
          rw [← mul_assoc, ← (scalar_commute c T).eq, mul_assoc]
        _ = scalar c * P * T := by
          simp only [MulAut.conj_apply, inv_inv, mul_assoc, mul_inv_cancel_left]
    simpa only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul]
      using congrArg Units.val hu

variable {G : Type*} [Group G] [Finite G]
  {N : Subgroup G} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}

theorem original_return_over (P : AssociatedProjective N θ) (σ : Galois)
    (c : inertia N θ → cyclotomicClosureˣ)
    (hc : ∀ n : N, c ⟨n.val, normal_le_inertia N θ n.property⟩ = 1)
    (T : (Matrix (Fin P.degree) (Fin P.degree) ℂ)ˣ)
    (hT : ∀ g : inertia N θ,
      (T : Matrix _ _ ℂ) * P.twistedMatrix 1 g.val σ =
        (((c g : cyclotomicClosure) : ℂ)) • P.complexMatrix g.val *
          (T : Matrix _ _ ℂ)) :
    ∃ V : (Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure)ˣ,
      ∀ g : inertia N θ,
        (V : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure) *
            (P.matrix g.val : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure).map σ =
          (c g : cyclotomicClosure) •
            (P.matrix g.val : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure) *
              (V : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure) := by
  letI : Nonempty (Fin P.degree) := ⟨⟨0, P.positive⟩⟩
  let φ : cyclotomicClosure →+* ℂ := cyclotomicClosure.subtype
  let R := normalRepresentation P
  let S := coordinateScalarExtension σ.toRingHom R
  let j : N → inertia N θ := fun n => ⟨n.val, normal_le_inertia N θ n.property⟩
  letI : Representation.IsIrreducible (coordinateScalarExtension φ R) :=
    normalRepresentation_complex_irreducible P
  letI : Representation.IsIrreducible (coordinateScalarExtension φ S) :=
    coordinateScalarExtension_irreducible_twice φ σ.toRingHom R
  have hincl : algebraMap cyclotomicClosure ℂ = cyclotomicClosure.subtype := rfl
  have hσcoe : (σ.toRingEquiv : cyclotomicClosure → cyclotomicClosure) = σ := rfl
  have hunitcoe (z : cyclotomicClosureˣ) :
      ((Units.map φ.toMonoidHom z : ℂˣ) : ℂ) = ((z : cyclotomicClosure) : ℂ) := rfl
  have ht (g : inertia N θ) :
      mapUnits φ (coefficient σ.toRingEquiv (P.matrix g.val)) =
        scalar (Units.map φ.toMonoidHom (c g)) *
          MulAut.conj T⁻¹ (mapUnits φ (P.matrix g.val)) := by
    apply (matrix_return_iff _ _ T _).mp
    simpa only [mapUnits_coe, coefficient_coe, AssociatedProjective.twistedMatrix,
      AssociatedProjective.complexMatrix, one_mul, inv_one, mul_one, hincl, hσcoe, hunitcoe, φ]
      using hT g
  obtain ⟨V, hV⟩ := BKNTOriginalIntertwinerDescentR51.exists_same_cochain_intertwiner_over
    φ S R (fun g : inertia N θ => coefficient σ.toRingEquiv (P.matrix g.val))
    (fun g : inertia N θ => P.matrix g.val) j (by
      intro n
      change coefficient σ.toRingEquiv (P.matrix n.val) =
        representationMatrixOver (coordinateScalarExtension σ.toRingHom (normalRepresentation P)) n
      rw [representationMatrixOver_coefficient, normalRepresentation_matrix])
    (fun n => (normalRepresentation_matrix P n).symm) c hc T⁻¹ ht
  refine ⟨V⁻¹, fun g => ?_⟩
  have hh := (matrix_return_iff (P.matrix g.val)
    (coefficient σ.toRingEquiv (P.matrix g.val)) V⁻¹ (c g)).mpr (by
      simpa only [inv_inv] using hV g)
  simpa only [coefficient_coe, hσcoe] using hh

end Feit.BKNTOriginalReturnOverR51

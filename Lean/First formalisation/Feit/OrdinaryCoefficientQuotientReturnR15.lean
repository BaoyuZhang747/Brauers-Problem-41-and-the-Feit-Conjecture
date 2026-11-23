import Feit.ProjectiveMatrixSemilinearR13

/-! Fixed normal traces give a quotient character for the SAME ordinary
representation. Multiplicativity is derived from its actual matrix hom and
quotient surjectivity, before the same return matrix is used semilinearly. -/
noncomputable section
namespace Feit.OrdinaryCoefficientQuotientReturnR15
open ProjectiveMatrixDuality ProjectiveMatrixSemilinearR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K H I : Type*} [Field K] [Group H]
  [Fintype I] [DecidableEq I] [Nonempty I]
  (N : Subgroup H) [N.Normal]

theorem quotient_return_mul (P : H →* (Matrix I I K)ˣ)
    (γ : K ≃+* K) (v : H ⧸ N → Kˣ) (S : (Matrix I I K)ˣ)
    (hS : ∀ h, coefficient γ (P h) =
      scalar (v (QuotientGroup.mk' N h)) * MulAut.conj S (P h))
    (q r : H ⧸ N) : v (q * r) = v q * v r := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N r
  rw [← map_mul (QuotientGroup.mk' N)]
  have he := hS (g * h)
  rw [map_mul P, map_mul (coefficient γ), map_mul (MulAut.conj S), hS g, hS h] at he
  have hm : (scalar (v (QuotientGroup.mk' N g)) * MulAut.conj S (P g)) *
      (scalar (v (QuotientGroup.mk' N h)) * MulAut.conj S (P h)) =
      scalar (v (QuotientGroup.mk' N g) * v (QuotientGroup.mk' N h)) *
        (MulAut.conj S (P g) * MulAut.conj S (P h)) := by
    rw [map_mul]
    exact (scalar_commute (v (QuotientGroup.mk' N h))
      (MulAut.conj S (P g))).symm.mul_mul_mul_comm _ _
  exact scalar_injective (mul_right_cancel (he.symm.trans hm))

variable [Finite H] (φ : K →+* ℂ)
  (Ξ : Representation K H (I → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ (Ξ.comp N.subtype))]

include φ in
theorem exists_return (γ : K ≃+* K)
    (hfix : ∀ l : N, γ (Representation.character (Ξ.comp N.subtype) l) =
      Representation.character (Ξ.comp N.subtype) l) :
    ∃ ν : H ⧸ N →* Kˣ,
      ∃ A : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K),
        (∀ l : N, ∀ x, A (Ξ l.val x) = Ξ l.val (A x)) ∧
        ∀ h x, A (Ξ h x) = (ν (QuotientGroup.mk' N h) : K) • Ξ h (A x) := by
  let P := representationMatrixOver Ξ
  have hleft (l : N) (h : H) : P (l.val * h) =
      representationMatrixOver (Ξ.comp N.subtype) l * P h := by
    rw [map_mul, representationMatrixOver_comp]
    rfl
  have hcov (h : H) (l : N) : MulAut.conj (P h)
      (representationMatrixOver (Ξ.comp N.subtype) l) =
      representationMatrixOver (Ξ.comp N.subtype) (conjugationAction N h l) := by
    change P h * P (l : H) * (P h)⁻¹ = P (h * (l : H) * h⁻¹)
    simp only [map_mul, map_inv]
  obtain ⟨v, S, hv, hS⟩ := exists_coefficient_return_over N φ (Ξ.comp N.subtype)
    P P.map_one hleft hcov γ hfix
  let ν : H ⧸ N →* Kˣ :=
    { toFun := v
      map_one' := hv
      map_mul' := quotient_return_mul N P γ v S hS }
  let A := matrixSemilinear γ S⁻¹
  have hret (h : H) (x : I → K) :
      A (Ξ h x) = (ν (QuotientGroup.mk' N h) : K) • Ξ h (A x) := by
    have ht := matrixSemilinear_of_conjugation γ S (P h)
      (v (QuotientGroup.mk' N h)) (hS h) x
    change A ((LinearMap.toMatrix' (Ξ h)).mulVec x) =
      (ν (QuotientGroup.mk' N h) : K) •
        (LinearMap.toMatrix' (Ξ h)).mulVec (A x) at ht
    simpa only [LinearMap.toMatrix'_mulVec] using ht
  refine ⟨ν, A, ?_, hret⟩
  intro l x
  have hl : QuotientGroup.mk' N l.val = 1 :=
    (QuotientGroup.eq_one_iff _).mpr l.property
  simpa only [hl, map_one, Units.val_one, one_smul] using hret l.val x

end Feit.OrdinaryCoefficientQuotientReturnR15

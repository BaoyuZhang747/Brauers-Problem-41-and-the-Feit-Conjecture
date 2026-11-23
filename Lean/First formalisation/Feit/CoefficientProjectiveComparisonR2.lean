import Feit.CoefficientNormalIntertwinersR2

/-! Quotient cochains and coefficient returns over the original field. -/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

variable {K G ι : Type*} [Field K] [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (N : Subgroup G) [N.Normal] (φ : K →+* ℂ)
  (ρ : Representation K N (ι → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]

include φ in
theorem exists_quotient_scalar_over
    (P Q : G → (Matrix ι ι K)ˣ) (hPone : P 1 = 1) (hQone : Q 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrixOver ρ n * P g)
    (hQleft : ∀ (n : N) g, Q (n.val * g) = representationMatrixOver ρ n * Q g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n))
    (hQcov : ∀ g n, MulAut.conj (Q g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n)) :
    ∃ c : G ⧸ N → Kˣ, c 1 = 1 ∧
      ∀ g, P g = scalar (c (QuotientGroup.mk' N g)) * Q g := by
  have hex : ∀ g, ∃ a : Kˣ, P g = scalar a * Q g := by
    intro g
    exact exists_scalar_over_of_conjugations_eq φ ρ (P g) (Q g)
      (fun n => (hPcov g n).trans (hQcov g n).symm)
  choose a ha using hex
  let c : G ⧸ N → Kˣ := fun q => a (InvariantCharacterIntertwiners.representative N q)
  have hcall (g : G) : P g = scalar (c (QuotientGroup.mk' N g)) * Q g := by
    let n := InvariantCharacterIntertwiners.normalPart N g
    let s := InvariantCharacterIntertwiners.representative N (QuotientGroup.mk' N g)
    have hns : n.val * s = g := InvariantCharacterIntertwiners.normalPart_factor N g
    calc
      P g = P (n.val * s) := congrArg P hns.symm
      _ = representationMatrixOver ρ n * P s := hPleft n s
      _ = representationMatrixOver ρ n * (scalar (a s) * Q s) := by rw [ha]
      _ = scalar (a s) * (representationMatrixOver ρ n * Q s) := by
        rw [← mul_assoc, ← (scalar_commute (a s) (representationMatrixOver ρ n)).eq,
          mul_assoc]
      _ = scalar (a s) * Q g := by rw [← hQleft, hns]
      _ = _ := rfl
  refine ⟨c, ?_, hcall⟩
  have h := hcall 1
  rw [hPone, hQone, map_one, mul_one] at h
  apply scalar_injective (ι := ι)
  simpa only [map_one] using h.symm

private theorem hom_conj {A B : Type*} [Group A] [Group B]
    (f : A →* B) (a b : A) : f (MulAut.conj a b) = MulAut.conj (f a) (f b) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

include φ in
/-- The coefficient return function and its matrix are constructed from
fixed normal character values. -/
theorem exists_coefficient_return_over
    (P : G → (Matrix ι ι K)ˣ) (hPone : P 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrixOver ρ n * P g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n))
    (σ : K ≃+* K) (hfix : ∀ n, σ (ρ.character n) = ρ.character n) :
    ∃ r : G ⧸ N → Kˣ, ∃ S : (Matrix ι ι K)ˣ, r 1 = 1 ∧
      ∀ g, coefficient σ (P g) = scalar (r (QuotientGroup.mk' N g)) * MulAut.conj S (P g) := by
  obtain ⟨S, hS⟩ := exists_normal_coefficient_matrix φ ρ σ hfix
  let R : G → (Matrix ι ι K)ˣ := fun g => MulAut.conj S⁻¹ (coefficient σ (P g))
  have hSinv (n : N) : MulAut.conj S⁻¹ (coefficient σ (representationMatrixOver ρ n)) =
      representationMatrixOver ρ n := by
    rw [hS, conj_comp, inv_mul_cancel, map_one, MulAut.one_apply]
  have hRone : R 1 = 1 := by simp only [R, hPone, map_one]
  have hRleft : ∀ (n : N) g, R (n.val * g) = representationMatrixOver ρ n * R g := by
    intro n g
    change MulAut.conj S⁻¹ (coefficient σ (P (n.val * g))) = _
    rw [hPleft, map_mul (coefficient σ), map_mul (MulAut.conj S⁻¹), hSinv]
  have hRcov : ∀ g n, MulAut.conj (R g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n) := by
    intro g n
    rw [← hSinv n, ← hSinv (conjugationAction N g n)]
    change MulAut.conj (MulAut.conj S⁻¹ (coefficient σ (P g)))
      (MulAut.conj S⁻¹ (coefficient σ (representationMatrixOver ρ n))) = _
    calc
      _ = MulAut.conj S⁻¹ (MulAut.conj (coefficient σ (P g))
          (coefficient σ (representationMatrixOver ρ n))) :=
        (hom_conj (MulAut.conj S⁻¹).toMonoidHom _ _).symm
      _ = _ := by rw [← coefficient_conj, hPcov]
  obtain ⟨r, hr, hR⟩ := exists_quotient_scalar_over N φ ρ R P
    hRone hPone hRleft hPleft hRcov hPcov
  refine ⟨r, S, hr, fun g => ?_⟩
  have hh := congrArg (MulAut.conj S) (hR g)
  change MulAut.conj S (MulAut.conj S⁻¹ (coefficient σ (P g))) =
    MulAut.conj S (scalar (r (QuotientGroup.mk' N g)) * P g) at hh
  simpa only [conj_comp, mul_inv_cancel, map_one, MulAut.one_apply,
    map_mul, conj_scalar] using hh

include φ in
/-- The same-field Schur comparison proves the exact duality cochain return
for a coefficient automorphism of K, without extending it to C. -/
theorem cochain_coefficient_return_over
    (P : G → (Matrix ι ι K)ˣ)
    (hP : ∀ n : N, P n.val = representationMatrixOver ρ n)
    (d : MulAut G) (hd : ∀ g, QuotientGroup.mk' N (d g) = QuotientGroup.mk' N g)
    (c r : G ⧸ N → Kˣ) (hc : c 1 = 1) (hr : r 1 = 1)
    (σ : K ≃+* K) (T S : (Matrix ι ι K)ˣ)
    (hT : ∀ g, P (d g) = scalar (c (QuotientGroup.mk' N g)) * MulAut.conj T (dual (P g)))
    (hS : ∀ g, coefficient σ (P g) = scalar (r (QuotientGroup.mk' N g)) * MulAut.conj S (P g))
    (q : G ⧸ N) : ProjectiveCochains.unitAction σ (c q) / c q = r q ^ 2 := by
  let U := coefficient σ T * dual S
  let V := S * T
  have hcomp := duality_coefficient_comparison (QuotientGroup.mk' N) d hd P c r σ T S hT hS
  have hnormal : ∀ n, MulAut.conj (dual U) (representationMatrixOver ρ n) =
      MulAut.conj (dual V) (representationMatrixOver ρ n) := by
    intro n
    have hn := hcomp n.val
    have hnq : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff n.val).mpr n.property
    simp only [hnq, hc, hr, map_one, inv_one, mul_one, one_mul] at hn
    have hh := congrArg dual hn
    simpa only [dual_conj, dual_dual, hP] using hh
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  have hconj : MulAut.conj U (dual (P g)) = MulAut.conj V (dual (P g)) := by
    have hh := congrArg dual
      (conjugations_eq_over_of_irreducible φ ρ (dual U) (dual V) hnormal (P g))
    simpa only [dual_conj, dual_dual] using hh
  have he := hcomp g
  change scalar (ProjectiveCochains.unitAction σ (c (QuotientGroup.mk' N g)) *
      (r (QuotientGroup.mk' N g))⁻¹) * MulAut.conj U (dual (P g)) =
    scalar (r (QuotientGroup.mk' N g) * c (QuotientGroup.mk' N g)) *
      MulAut.conj V (dual (P g)) at he
  rw [hconj] at he
  have hu := scalar_injective (mul_right_cancel he)
  have hh : ProjectiveCochains.unitAction σ (c (QuotientGroup.mk' N g)) =
      r (QuotientGroup.mk' N g) * c (QuotientGroup.mk' N g) * r (QuotientGroup.mk' N g) := by
    have hh := congrArg (fun z => z * r (QuotientGroup.mk' N g)) hu
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  rw [hh]
  simp only [div_eq_mul_inv, pow_two]
  calc
    _ = (r (QuotientGroup.mk' N g) * r (QuotientGroup.mk' N g)) *
      (c (QuotientGroup.mk' N g) * (c (QuotientGroup.mk' N g))⁻¹) := by ac_rfl
    _ = _ := by simp

end Feit.ProjectiveMatrixDuality

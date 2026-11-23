import Feit.CoefficientProjectiveComparisonR2
import Feit.DualityCochainFiniteOrderR2

/-!
# One coefficient-field duality cochain for every normal-character return

The normal duality and coefficient intertwiners are constructed directly
over the original field. In particular this applies with K = Qab and its
actual complex embedding, without any extension of its automorphisms to C.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

open ProjectiveCochains

variable {K G ι : Type*} [Field K] [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (N : Subgroup G) [N.Normal] (φ : K →+* ℂ)
  (ρ : Representation K N (ι → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
  (P : G → (Matrix ι ι K)ˣ)

private theorem hom_conj {A B : Type*} [Group A] [Group B]
    (f : A →* B) (a b : A) : f (MulAut.conj a b) = MulAut.conj (f a) (f b) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

theorem exists_duality_cochain_over
    (hPone : P 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrixOver ρ n * P g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n))
    (d : MulAut G) (hd : N.map d.toMonoidHom = N)
    (hchar : ∀ n, (coordinateScalarExtension φ ρ).character (normalAutomorphism N d hd n) =
      star ((coordinateScalarExtension φ ρ).character n)) :
    ∃ c : G ⧸ N → Kˣ, ∃ T : (Matrix ι ι K)ˣ,
      c 1 = 1 ∧ ∀ g,
        P (d g) = scalar (c (QuotientGroup.mk' N g)) * MulAut.conj T (dual (P g)) := by
  let a := normalAutomorphism N d hd
  obtain ⟨T, hT⟩ := exists_normal_duality_matrix_over φ ρ a hchar
  let ρa : Representation K N (ι → K) := ρ.comp a.toMonoidHom
  let : Representation.IsIrreducible (coordinateScalarExtension φ ρa) := by
    rw [show ρa = ρ.comp a.toMonoidHom from rfl, coordinateScalarExtension_domain_comp]
    exact (Feit.isIrreducible_comp_iff_of_surjective _ a.toMonoidHom a.surjective).mpr
      inferInstance
  let R : G → (Matrix ι ι K)ˣ := fun g => P (d g)
  let Q : G → (Matrix ι ι K)ˣ := fun g => MulAut.conj T (dual (P g))
  have hra (n : N) : representationMatrixOver ρa n = representationMatrixOver ρ (a n) :=
    representationMatrixOver_comp ρ a.toMonoidHom n
  have hRone : R 1 = 1 := by simp only [R, map_one, hPone]
  have hQone : Q 1 = 1 := by simp only [Q, hPone, map_one]
  have hRleft : ∀ (n : N) g, R (n.val * g) = representationMatrixOver ρa n * R g := by
    intro n g
    rw [hra]
    change P (d (n.val * g)) = representationMatrixOver ρ (a n) * P (d g)
    rw [map_mul]
    exact hPleft (a n) (d g)
  have hQleft : ∀ (n : N) g, Q (n.val * g) = representationMatrixOver ρa n * Q g := by
    intro n g
    rw [hra]
    change MulAut.conj T (dual (P (n.val * g))) =
      representationMatrixOver ρ (a n) * MulAut.conj T (dual (P g))
    rw [hPleft, map_mul dual, map_mul (MulAut.conj T), ← hT]
  have hRcov : ∀ g n, MulAut.conj (R g) (representationMatrixOver ρa n) =
      representationMatrixOver ρa (conjugationAction N g n) := by
    intro g n
    rw [hra, hra]
    change MulAut.conj (P (d g)) (representationMatrixOver ρ (a n)) =
      representationMatrixOver ρ (a (conjugationAction N g n))
    rw [hPcov]
    congr 1
    apply Subtype.ext
    change d g * d n * (d g)⁻¹ = d (g * n.val * g⁻¹)
    simp only [map_mul, map_inv]
  have hQcov : ∀ g n, MulAut.conj (Q g) (representationMatrixOver ρa n) =
      representationMatrixOver ρa (conjugationAction N g n) := by
    intro g n
    rw [hra, hra]
    change MulAut.conj (MulAut.conj T (dual (P g))) (representationMatrixOver ρ (a n)) =
      representationMatrixOver ρ (a (conjugationAction N g n))
    rw [hT n, hT (conjugationAction N g n)]
    calc
      _ = MulAut.conj T (MulAut.conj (dual (P g)) (dual (representationMatrixOver ρ n))) :=
        (hom_conj (MulAut.conj T).toMonoidHom _ _).symm
      _ = _ := by rw [← dual_conj, hPcov]
  obtain ⟨c, hc, he⟩ := exists_quotient_scalar_over N φ ρa R Q
    hRone hQone hRleft hQleft hRcov hQcov
  exact ⟨c, T, hc, he⟩

/-- The cochain is chosen before every coefficient automorphism. Both the
duality and all coefficient intertwiners live over K itself. -/
theorem exists_duality_cochain_all_returns
    (hPone : P 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrixOver ρ n * P g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n))
    (α : (G ⧸ N) → (G ⧸ N) → Kˣ)
    (hα : ∀ q r, IsOfFinOrder (α q r))
    (hfactor : HasMatrixFactor
      (fun g h => α (QuotientGroup.mk' N g) (QuotientGroup.mk' N h))
      (fun g => (P g : Matrix ι ι K)))
    (d : MulAut G) (hd : N.map d.toMonoidHom = N)
    (hquot : ∀ g, QuotientGroup.mk' N (d g) = QuotientGroup.mk' N g)
    (hchar : ∀ n, (coordinateScalarExtension φ ρ).character (normalAutomorphism N d hd n) =
      star ((coordinateScalarExtension φ ρ).character n)) :
    ∃ c : G ⧸ N → Kˣ, ∃ T : (Matrix ι ι K)ˣ,
      c 1 = 1 ∧
      (∀ g, P (d g) = scalar (c (QuotientGroup.mk' N g)) * MulAut.conj T (dual (P g))) ∧
      (∀ q r, coboundary c q r = α q r ^ 2) ∧
      (∀ q, IsOfFinOrder (c q)) ∧
      (∀ (σ : K ≃+* K), (∀ n, σ (ρ.character n) = ρ.character n) →
        ∃ r : G ⧸ N → Kˣ, ∃ S : (Matrix ι ι K)ˣ, r 1 = 1 ∧
          (∀ g, coefficient σ (P g) = scalar (r (QuotientGroup.mk' N g)) * MulAut.conj S (P g)) ∧
          ∀ q, unitAction σ (c q) / c q = r q ^ 2) ∧
      (∀ (g : G) (e : Kˣ), d g = g → P g = scalar e →
        c (QuotientGroup.mk' N g) = e ^ 2) := by
  obtain ⟨c, T, hc, hT⟩ := exists_duality_cochain_over N φ ρ P hPone hPleft hPcov d hd hchar
  refine ⟨c, T, hc, hT, ?_, ?_, ?_, ?_⟩
  · exact coboundary_of_duality (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      d hquot α P hfactor c T hT
  · exact duality_cochain_isOfFinOrder (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      d hquot α hα P hfactor c hc T hT
  · intro σ hfix
    obtain ⟨r, S, hr, hS⟩ := exists_coefficient_return_over N φ ρ P hPone hPleft hPcov σ hfix
    refine ⟨r, S, hr, hS, ?_⟩
    apply cochain_coefficient_return_over N φ ρ P (fun n => ?_) d hquot c r hc hr σ T S hT hS
    simpa only [mul_one, hPone] using hPleft n 1
  · intro g e hg he
    exact cochain_at_fixed_scalar (QuotientGroup.mk' N) d P c T hT g hg e he

end Feit.ProjectiveMatrixDuality

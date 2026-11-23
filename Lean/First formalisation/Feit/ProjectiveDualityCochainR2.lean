import Feit.ProjectiveNormalComparisonR2
import Feit.MatrixDualCharacterR2

/-!
# Construction of the duality cochain from the source character symmetry

An actual automorphism preserving the normal group and sending its
irreducible character to the dual gives a normal intertwiner. Schur's lemma
and normal equivariance then construct a normalized function on the actual
quotient. The factor, coefficient return and fixed-centralizer formulas
follow from the checked matrix calculations, with no d² = 1 assumption.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

open ProjectiveCochains

variable {G ι : Type*} [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (N : Subgroup G) [N.Normal]

def normalAutomorphism (d : MulAut G) (hd : N.map d.toMonoidHom = N) : MulAut N :=
  (d.subgroupMap N).trans (MulEquiv.subgroupCongr hd)

omit [Finite G] [N.Normal] in
@[simp] theorem normalAutomorphism_coe (d : MulAut G)
    (hd : N.map d.toMonoidHom = N) (n : N) :
    (normalAutomorphism N d hd n : G) = d n := rfl

private theorem hom_conj {A B : Type*} [Group A] [Group B]
    (f : A →* B) (a b : A) : f (MulAut.conj a b) = MulAut.conj (f a) (f b) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

variable (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
  (P : G → (Matrix ι ι ℂ)ˣ)

/-- Cochain and intertwiner existence are conclusions of the actual normal
character duality and the defining properties of an associated system. -/
theorem exists_duality_cochain
    (hPone : P 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrix ρ n * P g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrix ρ n) =
      representationMatrix ρ (conjugationAction N g n))
    (d : MulAut G) (hd : N.map d.toMonoidHom = N)
    (hchar : ∀ n, ρ.character (normalAutomorphism N d hd n) = star (ρ.character n)) :
    ∃ c : G ⧸ N → ℂˣ, ∃ T : (Matrix ι ι ℂ)ˣ,
      c 1 = 1 ∧ ∀ g,
        P (d g) = scalar (c (QuotientGroup.mk' N g)) * MulAut.conj T (dual (P g)) := by
  let a := normalAutomorphism N d hd
  obtain ⟨T, hT⟩ := exists_normal_duality_matrix ρ a hchar
  let ρa : Representation ℂ N (ι → ℂ) := ρ.comp a.toMonoidHom
  let : Representation.IsIrreducible ρa :=
    (Feit.isIrreducible_comp_iff_of_surjective ρ a.toMonoidHom a.surjective).mpr
      inferInstance
  let R : G → (Matrix ι ι ℂ)ˣ := fun g => P (d g)
  let Q : G → (Matrix ι ι ℂ)ˣ := fun g => MulAut.conj T (dual (P g))
  have hra (n : N) : representationMatrix ρa n = representationMatrix ρ (a n) := by
    apply Units.ext
    rfl
  have hRone : R 1 = 1 := by simp only [R, map_one, hPone]
  have hQone : Q 1 = 1 := by simp only [Q, hPone, map_one]
  have hRleft : ∀ (n : N) g, R (n.val * g) = representationMatrix ρa n * R g := by
    intro n g
    rw [hra]
    change P (d (n.val * g)) = representationMatrix ρ (a n) * P (d g)
    rw [map_mul]
    exact hPleft (a n) (d g)
  have hQleft : ∀ (n : N) g, Q (n.val * g) = representationMatrix ρa n * Q g := by
    intro n g
    rw [hra]
    change MulAut.conj T (dual (P (n.val * g))) =
      representationMatrix ρ (a n) * MulAut.conj T (dual (P g))
    rw [hPleft, map_mul dual, map_mul (MulAut.conj T), ← hT]
  have hRcov : ∀ g n, MulAut.conj (R g) (representationMatrix ρa n) =
      representationMatrix ρa (conjugationAction N g n) := by
    intro g n
    rw [hra, hra]
    change MulAut.conj (P (d g)) (representationMatrix ρ (a n)) =
      representationMatrix ρ (a (conjugationAction N g n))
    rw [hPcov]
    congr 1
    apply Subtype.ext
    change d g * d n * (d g)⁻¹ = d (g * n.val * g⁻¹)
    simp only [map_mul, map_inv]
  have hQcov : ∀ g n, MulAut.conj (Q g) (representationMatrix ρa n) =
      representationMatrix ρa (conjugationAction N g n) := by
    intro g n
    rw [hra, hra]
    change MulAut.conj (MulAut.conj T (dual (P g))) (representationMatrix ρ (a n)) =
      representationMatrix ρ (a (conjugationAction N g n))
    rw [hT n, hT (conjugationAction N g n)]
    calc
      _ = MulAut.conj T (MulAut.conj (dual (P g)) (dual (representationMatrix ρ n))) :=
        (hom_conj (MulAut.conj T).toMonoidHom _ _).symm
      _ = _ := by rw [← dual_conj, hPcov]
  obtain ⟨c, hc, he⟩ := exists_quotient_scalar N ρa R Q
    hRone hQone hRleft hQleft hRcov hQcov
  exact ⟨c, T, hc, he⟩

/-- One constructed cochain has all three required compatibilities. The
coefficient statement is uniform in every actual coefficient return. -/
theorem exists_duality_cochain_compatibilities
    (hPone : P 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrix ρ n * P g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrix ρ n) =
      representationMatrix ρ (conjugationAction N g n))
    (α : (G ⧸ N) → (G ⧸ N) → ℂˣ)
    (hfactor : HasMatrixFactor
      (fun g h => α (QuotientGroup.mk' N g) (QuotientGroup.mk' N h))
      (fun g => (P g : Matrix ι ι ℂ)))
    (d : MulAut G) (hd : N.map d.toMonoidHom = N)
    (hquot : ∀ g, QuotientGroup.mk' N (d g) = QuotientGroup.mk' N g)
    (hchar : ∀ n, ρ.character (normalAutomorphism N d hd n) = star (ρ.character n)) :
    ∃ c : G ⧸ N → ℂˣ, ∃ T : (Matrix ι ι ℂ)ˣ,
      c 1 = 1 ∧
      (∀ g, P (d g) = scalar (c (QuotientGroup.mk' N g)) * MulAut.conj T (dual (P g))) ∧
      (∀ q r, coboundary c q r = α q r ^ 2) ∧
      (∀ (σ : ℂ ≃+* ℂ) (r : G ⧸ N → ℂˣ) (S : (Matrix ι ι ℂ)ˣ),
        r 1 = 1 →
        (∀ g, coefficient σ (P g) = scalar (r (QuotientGroup.mk' N g)) *
          MulAut.conj S (P g)) →
        ∀ q, unitAction σ (c q) / c q = r q ^ 2) ∧
      (∀ (g : G) (e : ℂˣ), d g = g → P g = scalar e →
        c (QuotientGroup.mk' N g) = e ^ 2) := by
  obtain ⟨c, T, hc, hT⟩ := exists_duality_cochain N ρ P hPone hPleft hPcov d hd hchar
  refine ⟨c, T, hc, hT, ?_, ?_, ?_⟩
  · exact coboundary_of_duality (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      d hquot α P hfactor c T hT
  · intro σ r S hr hS q
    apply cochain_coefficient_return (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      N.subtype (fun n => (QuotientGroup.eq_one_iff n.val).mpr n.property)
      ρ P (fun n => ?_) d hquot c r hc hr σ T S hT hS q
    simpa only [Subgroup.subtype_apply, mul_one, hPone] using hPleft n 1
  · intro g e hg he
    exact cochain_at_fixed_scalar (QuotientGroup.mk' N) d P c T hT g hg e he

end Feit.ProjectiveMatrixDuality

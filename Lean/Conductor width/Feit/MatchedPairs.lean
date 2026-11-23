import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Defs
import Feit.Ordinary
import Feit.MatrixReturns

/-!
# Elementary group geometry for matched pairs

Source: the user-selected round-08 final-release-e manuscript,
`parts/reduction.tex`, labels `red:matched-pair` and `red:compositum`.

These lemmas formalise the elementary pullback step used before the projective
representation correspondence. They do not assert that correspondence, a field
compositum equality, primitive-character descent, or the Feit conclusion.
-/

namespace Feit

/-- The subgroup geometry appearing in a matched pair. The representation and
automorphism data are separate: this structure alone is not a matched pair. -/
structure MatchedPairGeometry {Ω : Type*} [Group Ω] (N H : Subgroup Ω) : Prop where
  normal : N.Normal
  centralizer_le : Subgroup.centralizer (N : Set Ω) ≤ H
  factor : ∀ ω : Ω, ∃ n : N, ∃ h : H, ω = (n : Ω) * (h : Ω)
  lower_proper : N ⊓ H < N

namespace MatchedPairGeometry

variable {Ω : Type*} [Group Ω] {N H : Subgroup Ω}

/-- Properness of the lower intersection forces properness of the supplement. -/
theorem supplement_ne_top (P : MatchedPairGeometry N H) : H ≠ ⊤ := by
  intro hH
  have heq : N ⊓ H = N := by simp [hH]
  exact (ne_of_lt P.lower_proper) heq

theorem supplement_lt_top (P : MatchedPairGeometry N H) : H < ⊤ :=
  lt_top_iff_ne_top.mpr P.supplement_ne_top

end MatchedPairGeometry

section Pullback

variable {Ω V A N₀ : Type*} [Group Ω] [Group V] [Group A] [Group N₀]

/-- If the kernel is contained in `H`, taking the inverse image of its image
recovers `H`. This is the membership step in the matched-pair pullback. -/
theorem matched_mem_image_iff (π : Ω →* A) (H : Subgroup Ω)
    (hker : π.ker ≤ H) (ω : Ω) : π ω ∈ H.map π ↔ ω ∈ H := by
  change ω ∈ (H.map π).comap π ↔ ω ∈ H
  rw [Subgroup.comap_map_eq_self hker]

/-- Two actions agreeing on a common normal group have the same lower
intersection after the matched-pair pullback. The embeddings are explicit. -/
theorem matched_pullback_lower_eq (π : Ω →* A) (c : V →* A)
    (i : N₀ →* Ω) (j : N₀ →* V) (H : Subgroup Ω)
    (hker : π.ker ≤ H) (compatible : ∀ n, c (j n) = π (i n)) :
    ((H.map π).comap c).comap j = H.comap i := by
  ext n
  change c (j n) ∈ H.map π ↔ i n ∈ H
  rw [compatible n]
  exact matched_mem_image_iff π H hker (i n)

/-- The action kernel always lies in the pulled-back lower group. When the
kernel is the centralizer, this gives the centralizer containment. -/
theorem matched_kernel_le_pullback (π : Ω →* A) (c : V →* A)
    (H : Subgroup Ω) : c.ker ≤ (H.map π).comap c :=
  Subgroup.ker_le_comap c (H.map π)

/-- Factoring lifts through `N₀ H` proves the analogous factorisation in any
group with the same action on `N₀`. No representation correspondence is used. -/
theorem matched_pullback_factor (π : Ω →* A) (c : V →* A)
    (i : N₀ →* Ω) (j : N₀ →* V) (H : Subgroup Ω)
    (surjective : Function.Surjective π)
    (compatible : ∀ n, c (j n) = π (i n))
    (factor : ∀ ω : Ω, ∃ n : N₀, ∃ h : H, ω = i n * (h : Ω))
    (v : V) :
    ∃ n : N₀, ∃ u : (H.map π).comap c, v = j n * (u : V) := by
  obtain ⟨ω, hω⟩ := surjective (c v)
  obtain ⟨n, h, hn⟩ := factor ω
  have hcv : c v = π (i n) * π (h : Ω) := by
    rw [← hω, hn, map_mul]
  have hu : (j n)⁻¹ * v ∈ (H.map π).comap c := by
    change c ((j n)⁻¹ * v) ∈ H.map π
    refine ⟨h, h.property, ?_⟩
    rw [map_mul, map_inv, compatible n, hcv]
    simp
  refine ⟨n, ⟨(j n)⁻¹ * v, hu⟩, ?_⟩
  simp

/-- The same factorisation restricts to every intermediate subgroup containing
the embedded normal group. This is the `J = N (J ∩ U)` step of the manuscript. -/
theorem matched_factor_intermediate (j : N₀ →* V) (U J : Subgroup V)
    (normal_le : j.range ≤ J)
    (factor : ∀ v : V, ∃ n : N₀, ∃ u : U, v = j n * (u : V))
    (v : J) : ∃ n : N₀, ∃ u : (J ⊓ U : Subgroup V), (v : V) = j n * (u : V) := by
  obtain ⟨n, u, h⟩ := factor (v : V)
  have hn : j n ∈ J := normal_le ⟨n, rfl⟩
  have hu : (u : V) ∈ J := by
    have hm := J.mul_mem (J.inv_mem hn) v.property
    rw [h] at hm
    simpa using hm
  exact ⟨n, ⟨(u : V), hu, u.property⟩, h⟩

end Pullback

noncomputable section

/-- The coordinate matrix of an actual representation on a finite coordinate
space. This is not an arbitrary matrix-valued character surrogate. -/
def representationCoordinateMatrix {G : Type*} [Monoid G] {d : ℕ}
    (R : Representation ℂ G (Fin d → ℂ)) (g : G) : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)) (R g)

@[simp]
theorem representationCoordinateMatrix_trace {G : Type*} [Monoid G] {d : ℕ}
    (R : Representation ℂ G (Fin d → ℂ)) (g : G) :
    Matrix.trace (representationCoordinateMatrix R g) = R.character g :=
  (LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)) (R g)).symm

/-- A simultaneous coefficient return, expressed by actual invertible matrices.
The single unit-valued homomorphism on `Ω / N` is used on both representations.
No assertion about induced characters or their fields is included here. -/
structure ComplexCommonReturn {Ω : Type*} [Group Ω]
    (N H : Subgroup Ω) [N.Normal] {r s : ℕ}
    (R : Representation ℂ Ω (Fin r → ℂ))
    (S : Representation ℂ H (Fin s → ℂ)) (σ : ℂ ≃ₐ[ℚ] ℂ) where
  returnCharacter : Ω ⧸ N →* ℂˣ
  upperConjugator : (Matrix (Fin r) (Fin r) ℂ)ˣ
  lowerConjugator : (Matrix (Fin s) (Fin s) ℂ)ˣ
  upper_return : ∀ ω : Ω,
    (upperConjugator : Matrix (Fin r) (Fin r) ℂ) *
        (representationCoordinateMatrix R ω).map σ =
      (returnCharacter (QuotientGroup.mk' N ω) : ℂ) •
        representationCoordinateMatrix R ω *
          (upperConjugator : Matrix (Fin r) (Fin r) ℂ)
  lower_return : ∀ h : H,
    (lowerConjugator : Matrix (Fin s) (Fin s) ℂ) *
        (representationCoordinateMatrix S h).map σ =
      (returnCharacter (QuotientGroup.mk' N (h : Ω)) : ℂ) •
        representationCoordinateMatrix S h *
          (lowerConjugator : Matrix (Fin s) (Fin s) ℂ)

namespace ComplexCommonReturn

variable {Ω : Type*} [Group Ω] {N H : Subgroup Ω} [N.Normal] {r s : ℕ}
  {R : Representation ℂ Ω (Fin r → ℂ)}
  {S : Representation ℂ H (Fin s → ℂ)} {σ : ℂ ≃ₐ[ℚ] ℂ}

/-- The common twist is trivial on the normal subgroup because it is an actual
character of the quotient, rather than an unconstrained scalar function. -/
theorem return_trivial_on_normal (P : ComplexCommonReturn N H R S σ) (n : N) :
    P.returnCharacter (QuotientGroup.mk' N (n : Ω)) = 1 := by
  have hn : QuotientGroup.mk' N (n : Ω) = 1 :=
    (QuotientGroup.eq_one_iff (n : Ω)).mpr n.property
  rw [hn, map_one]

/-- The actual matrix return implies the corresponding upper character return. -/
theorem upper_character_return (P : ComplexCommonReturn N H R S σ) (ω : Ω) :
    σ (R.character ω) =
      (P.returnCharacter (QuotientGroup.mk' N ω) : ℂ) * R.character ω := by
  have h := coefficient_trace_return σ.toRingEquiv P.upperConjugator
    (P.returnCharacter (QuotientGroup.mk' N ω) : ℂ)
    (representationCoordinateMatrix R ω) (P.upper_return ω)
  simpa only [representationCoordinateMatrix_trace, AlgEquiv.coe_ringEquiv] using h

/-- The same quotient character gives the lower character return. -/
theorem lower_character_return (P : ComplexCommonReturn N H R S σ) (h : H) :
    σ (S.character h) =
      (P.returnCharacter (QuotientGroup.mk' N (h : Ω)) : ℂ) * S.character h := by
  have hc := coefficient_trace_return σ.toRingEquiv P.lowerConjugator
    (P.returnCharacter (QuotientGroup.mk' N (h : Ω)) : ℂ)
    (representationCoordinateMatrix S h) (P.lower_return h)
  simpa only [representationCoordinateMatrix_trace, AlgEquiv.coe_ringEquiv] using hc

end ComplexCommonReturn

/-- A concrete complex-coefficient model of matched-pair data.

The intended manuscript uses `ℚab`. Equivalence between this complex model and
that definition needs a separate field-of-realisation/automorphism-extension
argument, which is not claimed here. In particular this is data only: no pair
existence, Clifford bijection, compositum identity or descent conclusion is a
field of this structure.

The action homomorphism uses `ω n ω⁻¹`; the manuscript's right conjugation
operation on functions is separately `f^z(n) = f(z⁻¹ n z)`.
-/
structure ComplexMatchedPairData {Ω : Type*} [Group Ω] [Finite Ω]
    (N H : Subgroup Ω) [N.Normal] (theta : OrdinaryIrreducibleCharacter N)
    (A : Subgroup (MulAut N)) where
  alpha : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup Ω)
  geometry : MatchedPairGeometry N H
  action : Ω →* A
  action_surjective : Function.Surjective action
  action_conjugation : ∀ (ω : Ω) (n : N),
    (((action ω : A) : MulAut N) n : Ω) = ω * (n : Ω) * ω⁻¹
  action_kernel : action.ker = Subgroup.centralizer (N : Set Ω)
  inner_mem : ∀ n : N, MulAut.conj n ∈ A
  theta_invariant : ∀ (a : A) (n : N),
    theta.character ((a : MulAut N) n) = theta.character n
  upperDimension : ℕ
  lowerDimension : ℕ
  upper : Representation ℂ Ω (Fin upperDimension → ℂ)
  lower : Representation ℂ H (Fin lowerDimension → ℂ)
  upper_affords : ∀ n : N, upper.character (n : Ω) = theta.character n
  lower_affords : ∀ m : (N ⊓ H : Subgroup Ω),
    lower.character ⟨(m : Ω), m.property.2⟩ = alpha.character m
  field_inclusion : theta.field ≤ alpha.field
  scalarCharacter : Subgroup.centralizer (N : Set Ω) →* ℂˣ
  upper_scalar : ∀ (d : Subgroup.centralizer (N : Set Ω))
      (v : Fin upperDimension → ℂ),
    upper (d : Ω) v = (scalarCharacter d : ℂ) • v
  lower_scalar : ∀ (d : Subgroup.centralizer (N : Set Ω))
      (v : Fin lowerDimension → ℂ),
    lower ⟨(d : Ω), geometry.centralizer_le d.property⟩ v =
      (scalarCharacter d : ℂ) • v
  coefficient_returns : ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
    (∀ x ∈ alpha.field, σ x = x) → Nonempty (ComplexCommonReturn N H upper lower σ)

namespace ComplexMatchedPairData

variable {Ω : Type*} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)}

theorem action_kernel_le_lower (P : ComplexMatchedPairData N H theta A) :
    P.action.ker ≤ H := by
  rw [P.action_kernel]
  exact P.geometry.centralizer_le

theorem lower_proper (P : ComplexMatchedPairData N H theta A) : H < ⊤ :=
  P.geometry.supplement_lt_top

/-- Affording the specified upper normal character forces the expected degree.
This says nothing about the arbitrary projective multiplicity in later steps. -/
theorem upperDimension_eq (P : ComplexMatchedPairData N H theta A) :
    P.upperDimension = theta.degree := by
  have h : (P.upperDimension : ℂ) = (theta.degree : ℂ) := by
    simpa using P.upper_affords (1 : N)
  exact Nat.cast_inj.mp h

theorem lowerDimension_eq (P : ComplexMatchedPairData N H theta A) :
    P.lowerDimension = P.alpha.degree := by
  have h : (P.lowerDimension : ℂ) = (P.alpha.degree : ℂ) := by
    have h₁ := P.lower_affords (1 : (N ⊓ H : Subgroup Ω))
    change P.lower.character (1 : H) = P.alpha.character 1 at h₁
    simpa using h₁
  exact Nat.cast_inj.mp h

/-- Fixing the lower character field fixes each upper normal character value.
This uses the stated field inclusion, not an unproved correspondence. -/
theorem fixes_theta (P : ComplexMatchedPairData N H theta A) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hσ : ∀ x ∈ P.alpha.field, σ x = x) (n : N) :
    σ (theta.character n) = theta.character n :=
  hσ _ (P.field_inclusion (mem_characterField theta.character n))

end ComplexMatchedPairData

end

end Feit

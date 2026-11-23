import Feit.CocycleCoverReturnsR2
import Feit.CocycleCoverGeometryR2
import Feit.ComponentSourceCondition

/-!
# A corrected projective pair on one finite central cover

Auxiliary adapter for the last paragraph of `duality_return.tex`.
One pair of fixed cyclotomic matrices with a common finite factor is
linearized on the existing cocycle cover. Shared projective return functions
become actual quotient characters, and shared full-centralizer scalars become
one actual scalar character. The original normal/intersection characters and
the entire original conjugation image are retained.

The projective multiplication, common-return and scalar equations are explicit
auxiliary hypotheses. Their derivation from the source virtual character and
duality data is not claimed by this module.
-/

noncomputable section
namespace Feit.CorrectedProjectiveMatchedPairR2
open CentralCocycleExtension ProjectiveMatrixDuality MatrixCocycleCoverR2
open CocycleCoverReturnsR2 CocycleCoverGeometryR2

universe u
variable {A Z : Type u} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* cyclotomicClosureˣ)
  (H : Subgroup A)

def centralizerProjection :
    Subgroup.centralizer (normal N α : Set (Extension N α)) →*
      Subgroup.centralizer (N : Set A) where
  toFun c := ⟨c.val.base, by
    exact (le_of_eq (centralizer_normal N α)) c.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def scalarValue (e : Subgroup.centralizer (N : Set A) → cyclotomicClosureˣ)
    (c : Subgroup.centralizer (normal N α : Set (Extension N α))) : cyclotomicClosureˣ :=
  ι c.val.scalar * e (centralizerProjection N α c)

variable {r s : ℕ}
  (P : A → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (Q : H → (Matrix (Fin s) (Fin s) cyclotomicClosure)ˣ)
  (hP1 : P 1 = 1) (hQ1 : Q 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (hQmul : ∀ a b : H, Q a * Q b = scalar
    (ι (α (QuotientGroup.mk' N a.val) (QuotientGroup.mk' N b.val))) * Q (a * b))

section Characters
variable (χ : OrdinaryIrreducibleCharacter N)
  (β : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A))
  (hχ : ∀ n : N, ((Matrix.trace (P n.val : Matrix (Fin r) (Fin r) cyclotomicClosure) : cyclotomicClosure) : ℂ) =
    χ.character n)
  (hβ : ∀ m : (N ⊓ H : Subgroup A),
    ((Matrix.trace (Q ⟨m.val, m.property.2⟩ : Matrix (Fin s) (Fin s) cyclotomicClosure) : cyclotomicClosure) : ℂ) =
      β.character m)

include hχ in
theorem upper_affords (n : normal N α) :
    ((upperRepresentation N α ι P hP1 hPmul).character n.val : ℂ) =
      (normalCharacter N α χ).character n := by
  have hn := congrArg Subtype.val ((normalEquiv N α).apply_symm_apply n)
  change normalInclusion N α ((normalEquiv N α).symm n) = n.val at hn
  rw [← hn, upperRepresentation_character, upperUnits_normal]
  exact hχ _

include hβ in
theorem lower_affords (m : (normal N α ⊓ lower N α H : Subgroup (Extension N α))) :
    ((lowerRepresentation N α ι H Q hQ1 hQmul).character ⟨m.val, m.property.2⟩ : ℂ) =
      (intersectionCharacter N α H β).character m := by
  have hm : m.val.scalar = 1 := by
    obtain ⟨n, hn⟩ := m.property.1
    exact (congrArg Extension.scalar hn).symm
  rw [lowerRepresentation_character, lowerUnits_apply]
  change ((Matrix.trace ((scalar (ι m.val.scalar) * Q (lowerProjection N α H
    ⟨m.val, m.property.2⟩) : (Matrix (Fin s) (Fin s) cyclotomicClosure)ˣ).val) : cyclotomicClosure) : ℂ) = _
  rw [hm, map_one, map_one, one_mul]
  exact hβ (originalIntersectionEquiv N α H m)

include hχ hP1 in
omit [N.Normal] in
theorem upper_dimension_pos : 0 < r := by
  have he : (r : ℂ) = (χ.degree : ℂ) := by
    simpa [hP1] using hχ 1
  have hr : r = χ.degree := Nat.cast_inj.mp he
  rw [hr]
  exact χ.degree_pos

end Characters

section Scalars
variable (hC : Subgroup.centralizer (N : Set A) ≤ H)
  (e : Subgroup.centralizer (N : Set A) → cyclotomicClosureˣ)
  (hPe : ∀ c : Subgroup.centralizer (N : Set A), P c.val = scalar (e c))
  (hQe : ∀ c : Subgroup.centralizer (N : Set A), Q ⟨c.val, hC c.property⟩ = scalar (e c))

include hPe in
theorem upper_scalar_units
    (c : Subgroup.centralizer (normal N α : Set (Extension N α))) :
    upperUnits N α ι P hP1 hPmul c.val = scalar (scalarValue N α ι e c) := by
  rw [upperUnits_apply]
  change scalar (ι c.val.scalar) * P (centralizerProjection N α c).val = _
  rw [hPe, ← map_mul]
  rfl

include hQe in
theorem lower_scalar_units
    (c : Subgroup.centralizer (normal N α : Set (Extension N α))) :
    lowerUnits N α ι H Q hQ1 hQmul
      ⟨c.val, centralizer_normal_le_lower N α H hC c.property⟩ = scalar (scalarValue N α ι e c) := by
  rw [lowerUnits_apply]
  change scalar (ι c.val.scalar) * Q
    ⟨(centralizerProjection N α c).val, hC (centralizerProjection N α c).property⟩ = _
  rw [hQe, ← map_mul]
  rfl

end Scalars

variable [Finite A] [Finite Z]

/-- Explicit projective equations produce all four matched-pair clauses on
the constructed finite cover; no final return character or geometry is assumed. -/
def matchedPair (hNH : N ⊔ H = ⊤)
    (hC : Subgroup.centralizer (N : Set A) ≤ H) (hM : N ⊓ H < N)
    (χ : OrdinaryIrreducibleCharacter N)
    (β : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A))
    (hχ : ∀ n : N, ((Matrix.trace (P n.val : Matrix (Fin r) (Fin r) cyclotomicClosure) : cyclotomicClosure) : ℂ) =
      χ.character n)
    (hβ : ∀ m : (N ⊓ H : Subgroup A),
      ((Matrix.trace (Q ⟨m.val, m.property.2⟩ : Matrix (Fin s) (Fin s) cyclotomicClosure) : cyclotomicClosure) : ℂ) =
        β.character m)
    (e : Subgroup.centralizer (N : Set A) → cyclotomicClosureˣ)
    (hPe : ∀ c : Subgroup.centralizer (N : Set A), P c.val = scalar (e c))
    (hQe : ∀ c : Subgroup.centralizer (N : Set A), Q ⟨c.val, hC c.property⟩ = scalar (e c))
    (hret : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure β.field σ →
      ∃ (v : A ⧸ N → cyclotomicClosureˣ)
        (U : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
        (V : (Matrix (Fin s) (Fin s) cyclotomicClosure)ˣ),
        (∀ a, U * coefficient σ.toRingEquiv (P a) =
          scalar (v (QuotientGroup.mk' N a)) * P a * U) ∧
        (∀ a : H, V * coefficient σ.toRingEquiv (Q a) =
          scalar (v (QuotientGroup.mk' N a.val)) * Q a * V)) :
    CyclotomicMatchedPairData (normal N α) (lower N α H)
      (normalCharacter N α χ) (conjugationImage (normal N α)) := by
  have hr := upper_dimension_pos N P hP1 χ hχ
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let R := upperRepresentation N α ι P hP1 hPmul
  let S := lowerRepresentation N α ι H Q hQ1 hQmul
  let geo := geometry N α H hNH hC hM
  let μ := scalarCharacter ((upperUnits N α ι P hP1 hPmul).comp
    (Subgroup.centralizer (normal N α : Set (Extension N α))).subtype)
    (scalarValue N α ι e) (upper_scalar_units N α ι P hP1 hPmul e hPe)
  refine cyclotomicMatchedPairOfRepresentations (normal N α) (lower N α H)
    (normalCharacter N α χ) (intersectionCharacter N α H β) geo R S
    (upper_affords N α ι P hP1 hPmul χ hχ)
    (lower_affords N α ι H Q hQ1 hQmul β hβ) μ ?_ ?_ ?_
  · intro c x
    change Matrix.toLin' (upperUnits N α ι P hP1 hPmul c.val).val x = _
    rw [upper_scalar_units N α ι P hP1 hPmul e hPe, scalar_coe]
    simp only [map_smul, Matrix.toLin'_one, LinearMap.smul_apply]
    rfl
  · intro c x
    change Matrix.toLin' (lowerUnits N α ι H Q hQ1 hQmul
      ⟨c.val, geo.centralizer_le c.property⟩).val x = _
    rw [lower_scalar_units N α ι H Q hQ1 hQmul hC e hQe, scalar_coe]
    simp only [map_smul, Matrix.toLin'_one, LinearMap.smul_apply]
    rfl
  · intro σ hσ
    obtain ⟨v, U, V, hU, hV⟩ := hret σ (by simpa only [intersectionCharacter_field] using hσ)
    refine ⟨{ returnCharacter := returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU
              upperConjugator := U
              lowerConjugator := V
              upper_return := ?_
              lower_return := ?_ }⟩
    · intro x
      change (U : Matrix (Fin r) (Fin r) cyclotomicClosure) *
        (LinearMap.toMatrix' (R x)).map σ = _
      change _ = (returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU
        (QuotientGroup.mk' (normal N α) x) : cyclotomicClosure) •
          LinearMap.toMatrix' (R x) * U.val
      rw [returnCharacter_mk, upperRepresentation_matrix]
      simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul,
        AlgEquiv.coe_ringEquiv]
        using congrArg Units.val (CocycleCoverReturnsR2.upper_return N α ι P hP1 hPmul
          σ.toRingEquiv v U hU x)
    · intro x
      change (V : Matrix (Fin s) (Fin s) cyclotomicClosure) *
        (LinearMap.toMatrix' (S x)).map σ = _
      change _ = (returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU
        (QuotientGroup.mk' (normal N α) x.val) : cyclotomicClosure) •
          LinearMap.toMatrix' (S x) * V.val
      rw [returnCharacter_mk, lowerRepresentation_matrix]
      simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul,
        AlgEquiv.coe_ringEquiv]
        using congrArg Units.val (CocycleCoverReturnsR2.lower_return N α ι H Q hQ1 hQmul
          σ.toRingEquiv v V hV x)

end Feit.CorrectedProjectiveMatchedPairR2

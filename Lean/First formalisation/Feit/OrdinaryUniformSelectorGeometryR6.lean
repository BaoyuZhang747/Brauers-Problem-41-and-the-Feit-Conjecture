import Feit.OrdinaryUniformNormalizerR6
import Feit.SelectedCentralScalarR6

/-! The literal source normalizer-character stabilizer contains the center
and is proper for the actual uniform strings k*a,...,k with k >= 2, a >= 1.
The selected character has the same normalized central restriction as the
original irreducible. Its original multiplicity-one condition remains explicit
only where the selected irreducible beta is used; no matched-pair, common-return,
perfectness or simple-central-quotient premise is imposed. -/

noncomputable section
namespace Feit.OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2
open OrdinaryUniformNormalizerR6 CenteredUnipotentCharacterValuesR2

section Center
variable {N : Type} [Group N] [Finite N] (U : Subgroup N) (η : Irr U)

theorem center_le_originalLower : Subgroup.center N ≤ originalLower U η := by
  intro z hz
  let y : Subgroup.normalizer (U : Set N) :=
    ⟨z, Subgroup.center_le_normalizer (U : Set N) hz⟩
  have he : U.normalizerMonoidHom y = 1 := by
    ext u
    change z * u.val * z⁻¹ = u.val
    rw [← Subgroup.mem_center_iff.mp hz u.val]
    group
  refine ⟨⟨y, ?_⟩, rfl⟩
  change U.normalizerMonoidHom y ∈ MulAction.stabilizer (MulAut U) η
  rw [he]
  exact one_mem _

def centerInclusion : Subgroup.center N →* originalLower U η :=
  Subgroup.inclusion (center_le_originalLower U η)

variable (χ : Irr N)
  (hmult : characterInnerProduct (η : U → ℂ)
    (χ.realization.representation.character ∘ U.subtype) = 1)

theorem beta_normalized_center (z : Subgroup.center N) :
    beta χ.realization.representation U η hmult (centerInclusion U η z) /
        beta χ.realization.representation U η hmult 1 = χ z.val / χ 1 := by
  have hself : Irr.LiesAbove (MonoidHom.id N) χ χ := by
    apply (Irr.liesAbove_iff_nonzero_intertwiner (MonoidHom.id N) χ χ).mpr
    change ∃ f : Representation.IntertwiningMap χ.realization.representation
      χ.realization.representation, f ≠ 0
    refine ⟨Representation.IntertwiningMap.id _, ?_⟩
    intro hf
    have he := congrArg (fun f : Representation.IntertwiningMap χ.realization.representation
        χ.realization.representation => f (fun _ => (1 : ℂ))
          ⟨0, χ.realization.degree_pos⟩) hf
    exact one_ne_zero he
  have he := SelectedCentralScalarR6.beta_central_ratio (MonoidHom.id N) χ χ hself
    U η hmult (centerInclusion U η z) z rfl
  have hd : beta χ.realization.representation U η hmult 1 ≠ 0 := by
    rw [Irr.apply_one]
    exact Nat.cast_ne_zero.mpr (Irr.degree_pos _).ne'
  rw [he, Irr.apply_one χ]
  exact mul_div_cancel_left₀ _ hd
end Center

section Linear
open SourceLinearStaircaseIsotypicR3 CenteredJordanSumR2
variable (K : Type) [Field K] [Finite K]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem linear_lower_lt_top (hsupport : ∃ s, 2 ≤ lengths s) :
    SourceLinearStaircaseIsotypicR3.lower K lengths p < ⊤ := by
  obtain ⟨s, hs⟩ := hsupport
  exact lt_of_le_of_lt
    (CentralSimplePSubgroupNormalizerR2.pair_stabilizer_le_normalizer
      (SourceLinearStaircaseIsotypicR3.upper K lengths)
      (SourceLinearStaircaseIsotypicR3.eta K lengths p))
    (linear_centered_normalizer_lt_top (K := K) lengths 1 (by decide) (by decide) s hs)

end Linear

section Unitary
open CenteredStandardSpecialUnitaryR3 CenteredUnitaryNoncentralR3
open CenteredUnitaryTransvectionsR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

local instance : Finite (standardSU F K hquad (∑ s, lengths s)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitary_upper_normalizer_lt_top (hsupport : ∃ s, 2 ≤ lengths s) :
    Subgroup.normalizer (upperImage F K hquad lengths :
      Set (standardSU F K hquad (∑ s, lengths s))) < ⊤ := by
  obtain ⟨s, hs⟩ := hsupport
  have hraw := unitary_centered_normalizer_lt_top F K hquad lengths 1
    (by decide) (by decide) s hs
  apply lt_top_iff_ne_top.mpr
  intro he
  letI : (upperImage F K hquad lengths).Normal := Subgroup.normalizer_eq_top_iff.mp he
  have heq : (upperImage F K hquad lengths).comap
      (standardSpecialUnitaryEquiv F K hquad lengths).toMonoidHom =
        specialUnitaryFiltration F K hquad lengths 1 (by decide) := by
    ext x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (standardSpecialUnitaryEquiv F K hquad lengths).injective hu⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
  have hn : (specialUnitaryFiltration F K hquad lengths 1 (by decide)).Normal := by
    rw [← heq]
    infer_instance
  exact (ne_of_lt hraw) (Subgroup.normalizer_eq_top_iff.mpr hn)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem unitary_lower_lt_top (hsupport : ∃ s, 2 ≤ lengths s) :
    StandardUnitaryStaircaseIsotypicR3.lower F K hquad lengths p < ⊤ :=
  lt_of_le_of_lt
    (CentralSimplePSubgroupNormalizerR2.pair_stabilizer_le_normalizer
      (upperImage F K hquad lengths) (upperEta F K hquad lengths p))
    (unitary_upper_normalizer_lt_top F K hquad lengths hsupport)
end Unitary

section Uniform
variable (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a)

include hk ha in
theorem linear_uniform_geometry (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths k a)) ≤
        SourceLinearStaircaseIsotypicR3.lower K (uniformLengths k a) p ∧
      SourceLinearStaircaseIsotypicR3.lower K (uniformLengths k a) p < ⊤ :=
  ⟨center_le_originalLower _ _, linear_lower_lt_top K (uniformLengths k a) p
    (uniform_nontrivial k a hk ha)⟩

include hk ha in
theorem unitary_uniform_geometry (F K : Type) [Field F] [Finite F]
    [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] :
    Subgroup.center (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)) ≤
        StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths k a) p ∧
      StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths k a) p < ⊤ := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact ⟨center_le_originalLower _ _, unitary_lower_lt_top F K hquad (uniformLengths k a) p
    (uniform_nontrivial k a hk ha)⟩

include hk ha in
theorem linear_uniform_selected_geometry (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (χ : Irr (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths k a)))
    (hmult : characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta K (uniformLengths k a) p :
        SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a) → ℂ)
      ((χ : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a)).subtype) = 1) :
    Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths k a)) ≤
        SourceLinearStaircaseIsotypicR3.lower K (uniformLengths k a) p ∧
      SourceLinearStaircaseIsotypicR3.lower K (uniformLengths k a) p < ⊤ ∧
      ∀ z : Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths k a)),
        SourceLinearStaircaseIsotypicR3.beta K (uniformLengths k a) p χ hmult
            (centerInclusion _ _ z) /
          SourceLinearStaircaseIsotypicR3.beta K (uniformLengths k a) p χ hmult 1 =
            χ z.val / χ 1 := by
  have hg := linear_uniform_geometry k a hk ha K p
  exact ⟨hg.1, hg.2, fun z => beta_normalized_center _ _ χ
    (SourceLinearStaircaseIsotypicR3.realization_multiplicity K (uniformLengths k a) p χ hmult) z⟩

section UnitarySelected
variable (F K : Type) [Field F] [Finite F]
    [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Finite (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hk ha in
theorem unitary_uniform_selected_geometry
    (χ : Irr (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)))
    (hmult : characterInnerProduct
      (StandardUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        StandardUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((χ : _ → ℂ) ∘ (StandardUnitaryStaircaseIsotypicR3.upper F K hquad
        (uniformLengths k a)).subtype) = 1) :
    Subgroup.center (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)) ≤
        StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths k a) p ∧
      StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths k a) p < ⊤ ∧
      ∀ z : Subgroup.center
          (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)),
        StandardUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p χ hmult
            (centerInclusion _ _ z) /
          StandardUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p χ hmult 1 =
            χ z.val / χ 1 := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  have hg := unitary_uniform_geometry k a hk ha F K hquad p
  exact ⟨hg.1, hg.2, fun z => beta_normalized_center _ _ χ
    (StandardUnitaryStaircaseIsotypicR3.realization_multiplicity F K hquad
      (uniformLengths k a) p χ hmult) z⟩
end UnitarySelected
end Uniform
end Feit.OrdinaryUniformSelectorGeometryR6

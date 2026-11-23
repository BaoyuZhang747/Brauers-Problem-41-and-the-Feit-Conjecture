import Feit.SelectorAutomorphismGeometryR2
import Feit.IsotypicStabilizerTraceR2
import Feit.BKNTInductiveCondition

/-! The actual automorphism stabilizers in cla:selector. I fixes χ, while I0
fixes χ and preserves both U and η. Its inner preimage is proved to be the
same normalizer-character stabilizer used for the actual isotypic subspace. -/

noncomputable section
namespace Feit.SelectorStabilizerGeometryR2

variable {N : Type} [Group N]

def automorphisms (χ : Irr N) : Subgroup (MulAut N) := MulAction.stabilizer (MulAut N) χ

theorem automorphisms_fixed (χ : Irr N) (a : automorphisms χ) (n : N) :
    χ (a.val n) = χ n := (Irr.automorphism_eq_self_iff _ χ).mp a.property n

theorem inner_le_automorphisms (χ : Irr N) :
    (MulAut.conj : N →* MulAut N).range ≤ automorphisms χ := by
  rintro _ ⟨n, rfl⟩
  exact (Irr.automorphism_eq_self_iff _ χ).mpr (fun m => χ.apply_conj m n)

def restrictionHom (U : Subgroup N) : BKNT.subgroupAutomorphisms U →* MulAut U where
  toFun := BKNT.restrictedAutomorphism U
  map_one' := by ext u; rfl
  map_mul' a b := by ext u; rfl

@[simp] theorem restrictionHom_apply_val (U : Subgroup N)
    (a : BKNT.subgroupAutomorphisms U) (u : U) :
    (restrictionHom U a u : N) = a.val u := rfl

def preservingCharacter (U : Subgroup N) (η : Irr U) :
    Subgroup (BKNT.subgroupAutomorphisms U) :=
  (MulAction.stabilizer (MulAut U) η).comap (restrictionHom U)

def lowerAutomorphisms (χ : Irr N) (U : Subgroup N) (η : Irr U) : Subgroup (MulAut N) :=
  ((preservingCharacter U η).map (BKNT.subgroupAutomorphisms U).subtype) ⊓ automorphisms χ

theorem lower_le_preserving (χ : Irr N) (U : Subgroup N) (η : Irr U) :
    lowerAutomorphisms χ U η ≤ BKNT.subgroupAutomorphisms U := by
  rintro a ⟨⟨b, _, hb⟩, _⟩
  exact hb ▸ b.property

theorem lower_le_automorphisms (χ : Irr N) (U : Subgroup N) (η : Irr U) :
    lowerAutomorphisms χ U η ≤ automorphisms χ := inf_le_right

def lowerRestriction (χ : Irr N) (U : Subgroup N) (η : Irr U) :
    lowerAutomorphisms χ U η →* MulAut U :=
  (restrictionHom U).comp (Subgroup.inclusion (lower_le_preserving χ U η))

@[simp] theorem lowerRestriction_apply_val (χ : Irr N) (U : Subgroup N) (η : Irr U)
    (a : lowerAutomorphisms χ U η) (u : U) :
    (lowerRestriction χ U η a u : N) = a.val u := rfl

theorem lower_eta_fixed (χ : Irr N) (U : Subgroup N) (η : Irr U)
    (a : lowerAutomorphisms χ U η) (u : U) :
    η (lowerRestriction χ U η a u) = η u := by
  obtain ⟨b, hb, hba⟩ := a.property.1
  have he : Subgroup.inclusion (lower_le_preserving χ U η) a = b :=
    Subtype.ext hba.symm
  change η (restrictionHom U (Subgroup.inclusion (lower_le_preserving χ U η) a) u) = _
  rw [he]
  exact (Irr.automorphism_eq_self_iff _ η).mp hb u

/-- The source subgroup M is the actual range of the ordinary normalizer
stabilizer inclusion, not an independently chosen subgroup. -/
def originalLower (U : Subgroup N) (η : Irr U) : Subgroup N :=
  (IsotypicStabilizerTraceR2.inclusion U η).range

theorem inner_preimage_eq_originalLower (χ : Irr N) (U : Subgroup N) (η : Irr U) :
    SelectorAutomorphismGeometryR2.originalLower (lowerAutomorphisms χ U η) =
      originalLower U η := by
  ext n
  constructor
  · rintro ⟨⟨a, ha, han⟩, _⟩
    have hn : n ∈ Subgroup.normalizer (U : Set N) := by
      apply Subgroup.mem_normalizer_iff.mpr
      intro x
      have h := a.property x
      change a.val x ∈ U ↔ x ∈ U at h
      rw [show a.val = MulAut.conj n from han] at h
      exact h.symm
    have he : restrictionHom U a = U.normalizerMonoidHom ⟨n, hn⟩ := by
      ext u
      change a.val u = n * (u : N) * n⁻¹
      rw [show a.val = MulAut.conj n from han]
      rfl
    have hη : U.normalizerMonoidHom ⟨n, hn⟩ ∈ MulAction.stabilizer (MulAut U) η := by
      rw [← he]
      exact ha
    exact ⟨⟨⟨n, hn⟩, hη⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    let n : N := IsotypicStabilizerTraceR2.inclusion U η y
    have hn : n ∈ Subgroup.normalizer (U : Set N) := y.val.property
    let a : BKNT.subgroupAutomorphisms U := ⟨MulAut.conj n, fun x =>
      ((Subgroup.mem_normalizer_iff.mp hn) x).symm⟩
    have he : restrictionHom U a = U.normalizerMonoidHom y.val := by ext u; rfl
    refine ⟨⟨a, ?_, rfl⟩, inner_le_automorphisms χ ⟨n, rfl⟩⟩
    change restrictionHom U a ∈ MulAction.stabilizer (MulAut U) η
    rw [he]
    exact y.property

end Feit.SelectorStabilizerGeometryR2

import Feit.SkewLeviFiberEquiv

/-! Exact normal-product and diagonal-centralizer subgroups in the original
skew-Levi fibre product. These are literal subgroups of the given A and B. -/

noncomputable section
namespace Feit.SkewLeviFiberProduct

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal] (B : Subgroup A)

abbrev normalProduct : Subgroup (Fiber N B) :=
  VirtualFiberProduct.normal (QuotientGroup.mk' N) ((QuotientGroup.mk' N).comp B.subtype)

def normalPair : (N × N.subgroupOf B) →* Fiber N B where
  toFun p := ⟨(p.1.val, p.2.val), by
    have hn : QuotientGroup.mk' N p.1.val = 1 := (QuotientGroup.eq_one_iff _).mpr p.1.property
    have hm : QuotientGroup.mk' N p.2.val.val = 1 := (QuotientGroup.eq_one_iff _).mpr p.2.property
    exact hn.trans hm.symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem normalPair_mem (p : N × N.subgroupOf B) : normalPair N B p ∈ normalProduct N B :=
  (QuotientGroup.eq_one_iff _).mpr p.1.property

/-- N×(N∩B) is precisely the actual normal kernel in the fibre product. -/
def normalProductEquiv : (N × N.subgroupOf B) ≃* normalProduct N B where
  toFun p := ⟨normalPair N B p, normalPair_mem N B p⟩
  invFun x :=
    (⟨x.val.val.1, (QuotientGroup.eq_one_iff _).mp x.property⟩,
      ⟨x.val.val.2, (QuotientGroup.eq_one_iff x.val.val.2.val).mp
        (x.val.property.symm.trans x.property)⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem normalProductEquiv_apply (p : N × N.subgroupOf B) :
    (normalProductEquiv N B p).val = normalPair N B p := rfl

theorem normalPair_range : (normalPair N B).range = normalProduct N B := by
  ext g
  constructor
  · rintro ⟨p, rfl⟩
    exact normalPair_mem N B p
  · intro hg
    refine ⟨(normalProductEquiv N B).symm ⟨g, hg⟩, ?_⟩
    exact congrArg Subtype.val ((normalProductEquiv N B).apply_symm_apply ⟨g, hg⟩)

@[simp] theorem normalPair_as_semidirect (n : N) (m : N.subgroupOf B) :
    normalPair N B (n, m) =
      equivalence N B ⟨n * (⟨m.val.val, m.property⟩ : N)⁻¹, m.val⟩ :=
  (normal_pair N B n m).symm

/-- The entire centralizer that lies in B, not merely the center of A. -/
abbrev centralizerInB : Subgroup B := (Subgroup.centralizer (N : Set A)).subgroupOf B

def centralizerDiagonal : centralizerInB N B →* Fiber N B where
  toFun c := ⟨(c.val.val, c.val), rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem centralizerDiagonal_fst (c : centralizerInB N B) :
    (centralizerDiagonal N B c).val.1 = c.val.val := rfl

@[simp] theorem centralizerDiagonal_snd (c : centralizerInB N B) :
    (centralizerDiagonal N B c).val.2 = c.val := rfl

theorem centralizerDiagonal_injective : Function.Injective (centralizerDiagonal N B) := by
  intro c d h
  apply Subtype.ext
  exact congrArg (fun g : Fiber N B => g.val.2) h

@[simp] theorem centralizerDiagonal_inverse_left (c : centralizerInB N B) :
    ((equivalence N B).symm (centralizerDiagonal N B c)).left = 1 := by
  apply Subtype.ext
  exact mul_inv_cancel c.val.val

end Feit.SkewLeviFiberProduct

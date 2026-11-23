import Feit.CyclicLiftCentralizerScalarR23
import Feit.CyclicLiftQuotientR14

/-! The explicit outer-faithfulness and centerlessness assumptions in the
matched-pair clauses of hc:fixed-pair and hc:opposite-pair give trivial
centralizer in the SAME actual cyclic semidirect product. The lower group
is the prescribed cyclic-lift carrier, with its actual power relation. -/
noncomputable section
namespace Feit.CyclicOuterFaithfulGeometryR24
open CyclicAutomorphismAmbient (Ambient normal)
open CyclicLiftGeometryR14 (lower lower_le_normal)
open CyclicLiftQuotientR14 (carrier)

variable {G : Type*} [Group G] [Fintype G] (phi : MulAut G)

/-- Literal trivial intersection of the field subgroup with inner automorphisms. -/
theorem centralizer_right_eq_one
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (c : Ambient phi)
    (hc : c ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) :
    c.right = 1 := by
  apply Subtype.ext
  have hi : c.right.val ∈
      Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range :=
    ⟨c.right.property, ⟨c.left⁻¹,
      (CyclicLiftCentralizerScalarR23.right_eq_conj_inv phi c hc).symm⟩⟩
  rw [houter] at hi
  exact Subgroup.mem_bot.mp hi

theorem centralizer_eq_one
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (c : Ambient phi)
    (hc : c ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) : c = 1 := by
  have hr := centralizer_right_eq_one phi houter c hc
  have hl : c.left ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    simpa only [hr, Subgroup.coe_one, MulAut.one_apply] using
      CyclicLiftCentralizerScalarR23.normal_commutation phi c hc x
  rw [hcenter] at hl
  apply SemidirectProduct.ext
  · exact Subgroup.mem_bot.mp hl
  · exact hr

theorem centralizer_eq_bot
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) :
    Subgroup.centralizer (normal phi : Set (Ambient phi)) = ⊥ := by
  apply bot_unique
  intro c hc
  exact Subgroup.mem_bot.mpr (centralizer_eq_one phi houter hcenter c hc)

/-- All four matched-pair geometry clauses for the original cyclic-lift carrier.
The scalar and common-return representation clauses remain separate. -/
theorem geometry
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥)
    (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n)
    (hpow : n ^ r ∈ L) (hproper : L < ⊤) :
    MatchedPairGeometry (normal phi) (carrier phi L n) where
  normal := inferInstance
  centralizer_le := by
    rw [centralizer_eq_bot phi houter hcenter]
    exact bot_le
  factor := by
    intro x
    have hx : x ∈ normal phi ⊔ carrier phi L n := by
      rw [CyclicLiftQuotientR14.ambient_cover]
      trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.symm⟩
  lower_proper := by
    rw [inf_comm, CyclicLiftQuotientR14.intersection phi L n hL hn r horder hfix hpow]
    refine lt_of_le_of_ne (lower_le_normal phi L) ?_
    intro heq
    apply (ne_of_lt hproper)
    apply top_unique
    intro x _
    have hx : SemidirectProduct.inl x ∈ lower phi L := by
      rw [heq]
      exact (CyclicAutomorphismAmbient.normalEquiv phi x).property
    obtain ⟨y, hy, hxy⟩ := hx
    exact (SemidirectProduct.inl_injective hxy) ▸ hy

end Feit.CyclicOuterFaithfulGeometryR24

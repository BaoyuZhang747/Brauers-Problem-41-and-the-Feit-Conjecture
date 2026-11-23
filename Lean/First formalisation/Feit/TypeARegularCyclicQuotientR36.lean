import Feit.RegularSubgroupKernelR8
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
The actual cyclic quotient of the no-pure-graph regular B0. The two word
arguments are literally the same selected word. The input intersection and
normalization are the existing original linear/unitary source results; the
projection is their full semilinear right coordinate, not its field quotient.
Normality, the quotient map, and the selected quotient generator are derived.
-/
noncomputable section
namespace Feit.TypeARegularCyclicQuotientR36

variable {G E Q : Type*} [Group G] [Group E] [Group Q]

/-- The literal doubled-word B0 quotient and its actual selected generator. -/
theorem quotient_data (j : G →* E) (pi : E →* Q) (L : Subgroup G) (a : E)
    (hpi : pi.ker = j.range)
    (hnormal : Subgroup.closure ({a, a} : Set E) ≤
      Subgroup.normalizer (L.map j : Set E))
    (hregular : Subgroup.closure ({a, a} : Set E) ⊓ j.range ≤ L.map j) :
    let B0 := L.map j ⊔ Subgroup.closure ({a, a} : Set E)
    let H := (L.map j).subgroupOf B0
    let aB : B0 := ⟨a, Subgroup.mem_sup_right
      (Subgroup.subset_closure (by simp))⟩
    ∃ hN : H.Normal, letI := hN
      ∃ e : B0 ⧸ H ≃* Subgroup.zpowers (pi a),
        (∀ x : B0, (e (QuotientGroup.mk' H x) : Q) = pi (x : E)) ∧
        e (QuotientGroup.mk' H aB) = ⟨pi a, Subgroup.mem_zpowers _⟩ ∧
        orderOf (QuotientGroup.mk' H aB) = orderOf (pi a) ∧
        Subgroup.zpowers (QuotientGroup.mk' H aB) = ⊤ ∧
        Nat.card (B0 ⧸ H) = orderOf (pi a) := by
  let W := Subgroup.closure ({a, a} : Set E)
  let B0 := L.map j ⊔ W
  let H := (L.map j).subgroupOf B0
  let aB : B0 := ⟨a, Subgroup.mem_sup_right
    (Subgroup.subset_closure (by simp))⟩
  let f : B0 →* Q := pi.comp B0.subtype
  have hk : f.ker = H :=
    RegularSubgroupKernelR8.restricted_kernel j L W hnormal hregular pi hpi
  have hW : W = Subgroup.zpowers a := by
    change Subgroup.closure ({a, a} : Set E) = Subgroup.zpowers a
    rw [Set.insert_eq_of_mem (by simp : a ∈ ({a} : Set E)),
      ← Subgroup.zpowers_eq_closure]
  have hr : f.range = Subgroup.zpowers (pi a) := by
    calc
      f.range = W.map pi :=
        RegularSubgroupKernelR8.restricted_range j L W hnormal pi hpi
      _ = Subgroup.zpowers (pi a) := by rw [hW, MonoidHom.map_zpowers]
  have hN : H.Normal := by
    rw [← hk]
    infer_instance
  refine ⟨hN, ?_⟩
  letI := hN
  let e : B0 ⧸ H ≃* Subgroup.zpowers (pi a) :=
    (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))
  have he : ∀ x : B0, (e (QuotientGroup.mk' H x) : Q) = pi (x : E) := by
    intro x
    rfl
  have ha : e (QuotientGroup.mk' H aB) = ⟨pi a, Subgroup.mem_zpowers _⟩ :=
    Subtype.ext (he aB)
  have ho : orderOf (QuotientGroup.mk' H aB) = orderOf (pi a) := by
    calc
      _ = orderOf (e (QuotientGroup.mk' H aB)) :=
        (e.orderOf_eq (QuotientGroup.mk' H aB)).symm
      _ = orderOf (pi a) := by rw [ha, Subgroup.orderOf_mk]
  have hg : Subgroup.zpowers (QuotientGroup.mk' H aB) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (e x).property
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨z, e.injective ?_⟩
    rw [map_zpow, ha]
    exact Subtype.ext hz
  exact ⟨e, he, ha, ho, hg,
    (Nat.card_congr e.toEquiv).trans (Nat.card_zpowers (pi a))⟩

end Feit.TypeARegularCyclicQuotientR36

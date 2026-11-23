import Feit.ProjectiveDiagonalCentralizerR6
import Feit.WeightedStaircaseSupportR6

/-! Actual scalar-permuting cosets of the full projective diagonal centralizer.
The indexing group is the full multiplicity stabilizer, derived from the
original matrix entries; its finite root-group structure is also derived. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ProjectiveCentralizerCosetsR6
open Matrix FullProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6 WeightedStaircaseSupportR6

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I] (lam : I→Kˣ)

theorem support_eq_range : support (multiplicity K I lam)=Set.range lam := by
  ext x
  change Fintype.card {i : I // lam i=x}≠0 ↔ ∃ i,lam i=x
  rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨i,hi⟩⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨⟨i,hi⟩⟩⟩

instance support_finite : Finite (support (multiplicity K I lam)) := by
  rw [support_eq_range]
  exact (Set.finite_range lam).to_subtype

variable [Nonempty I]

theorem stabilizer_finite : Finite (stabilizer (multiplicity K I lam)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply finite_stabilizer (multiplicity K I lam) (lam := lam i)
  rw [support_eq_range]
  exact ⟨i,rfl⟩

theorem stabilizer_roots : stabilizer (multiplicity K I lam)=
    rootsOfUnity (Nat.card (stabilizer (multiplicity K I lam))) K := by
  let := stabilizer_finite K I lam
  exact finite_subgroup_eq_roots _

theorem stabilizer_order_coprime (p : ℕ) [Fact p.Prime] [CharP K p] :
    (Nat.card (stabilizer (multiplicity K I lam))).Coprime p := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply finite_stabilizer_card_coprime (multiplicity K I lam) (lam := lam i) _ p
  rw [support_eq_range]
  exact ⟨i,rfl⟩

def quotientEquiv :
    fullCentralizer K I (diagonalUnit K I lam) ⧸
      (Subgroup.centralizer {diagonalUnit K I lam}).subgroupOf
        (fullCentralizer K I (diagonalUnit K I lam)) ≃*
      stabilizer (multiplicity K I lam) :=
  (centralizerQuotientEquiv K I (diagonalUnit K I lam)).trans
    (MulEquiv.subgroupCongr (multiplier_range K I lam))

theorem quotientEquiv_mk (g : fullCentralizer K I (diagonalUnit K I lam)) :
    (quotientEquiv K I lam (QuotientGroup.mk'
      ((Subgroup.centralizer {diagonalUnit K I lam}).subgroupOf
        (fullCentralizer K I (diagonalUnit K I lam))) g)).val=
      multiplierHom K I (diagonalUnit K I lam) g := rfl

theorem exists_representative_centralizer_factor
    (g : fullCentralizer K I (diagonalUnit K I lam)) :
    ∃ z : stabilizer (multiplicity K I lam),
      ∃ c : Subgroup.centralizer {diagonalUnit K I lam},
        g.val=representative K I lam z.val z.property*c.val := by
  let z := multiplierHom K I (diagonalUnit K I lam) g
  have hz : z∈stabilizer (multiplicity K I lam) := by
    rw [← multiplier_range]
    exact ⟨g,rfl⟩
  let r : fullCentralizer K I (diagonalUnit K I lam) :=
    ⟨representative K I lam z hz,representative_mem K I lam z hz⟩
  have hr : multiplierHom K I (diagonalUnit K I lam) r=z :=
    (multiplier_eq_iff K I _ r z).mpr (representative_spec K I lam z hz)
  have hc : r⁻¹*g∈(multiplierHom K I (diagonalUnit K I lam)).ker := by
    change multiplierHom K I (diagonalUnit K I lam) (r⁻¹*g)=1
    rw [map_mul,map_inv,hr]
    exact inv_mul_cancel z
  rw [multiplier_ker] at hc
  refine ⟨⟨z,hz⟩,⟨(r⁻¹*g).val,hc⟩,?_⟩
  change g.val=r.val*(r.val⁻¹*g.val)
  exact (mul_inv_cancel_left _ _).symm

end Feit.ProjectiveCentralizerCosetsR6

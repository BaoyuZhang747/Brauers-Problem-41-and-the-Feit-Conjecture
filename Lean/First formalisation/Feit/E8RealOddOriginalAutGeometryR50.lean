import Feit.E8RealOddOriginalPrescribedActorR50
import Feit.TitsAutomorphismGeometryR37

/-! Bind the real-odd actor to literal Aut(S), its inner subgroup and the
image of the SAME proper lower M. The period remains the outer order and
the power relation is phi^f=conj(n), not phi^f=1. The given E0 is preserved.
Only the existing generic simple-group centralizer theorem is reused. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalAutGeometryR50
open NormalizerCyclicQuotientR14 (carrier)
open CharacterExtensions (quotientPreimage)

variable {S : Type*} [Group S] [Finite S]

theorem original_conjugation_covariance (phi : MulAut S) (s : S) :
    MulAut.conj (phi s) = phi * MulAut.conj s * phi⁻¹ := by
  ext x
  simp [MulAut.conj_apply, map_mul, map_inv]

theorem original_lower_normalized (M : Subgroup S) (phi : MulAut S)
    (hstable : ∀ s, phi s ∈ M ↔ s ∈ M) :
    phi ∈ Subgroup.normalizer (M.map (MulAut.conj : S →* MulAut S) : Set (MulAut S)) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨phi s, (hstable s).2 hs, original_conjugation_covariance phi s⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨phi.symm s, (hstable (phi.symm s)).1 (by simpa using hs), ?_⟩
    have hc := original_conjugation_covariance phi (phi.symm s)
    simp only [MulEquiv.apply_symm_apply] at hc
    exact mul_left_cancel (mul_right_cancel (hc.symm.trans he))

theorem original_inner_lower_proper [IsSimpleGroup S]
    (hnonabelian : ¬ IsMulCommutative S) (M : Subgroup S) (hM : M < ⊤) :
    M.map (MulAut.conj : S →* MulAut S) < innerAutomorphisms S := by
  have hinj := (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
  change M.map (MulAut.conj : S →* MulAut S) < (MulAut.conj : S →* MulAut S).range
  rw [MonoidHom.range_eq_map]
  exact (Subgroup.map_lt_map_iff_of_injective hinj).2 hM

variable [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
  (M : Subgroup S) (hM : M < ⊤) (phi : MulAut S)
  (hstable : ∀ s, phi s ∈ M ↔ s ∈ M)
  (f : ℕ) (horder : orderOf (outerAutomorphismMap S phi) = f)
  (n : S) (hn : n ∈ M) (hpower : phi ^ f = MulAut.conj n)
  (hgen : Subgroup.zpowers (outerAutomorphismMap S phi) = ⊤)

include hstable horder hn hpower in
theorem original_inner_intersection :
    innerAutomorphisms S ⊓ carrier (M.map (MulAut.conj : S →* MulAut S)) phi =
      M.map (MulAut.conj : S →* MulAut S) :=
  E8RealOddOriginalPrescribedActorR50.original_intersection
    (innerAutomorphisms S) (M.map (MulAut.conj : S →* MulAut S)) phi
    (M.map_le_range (MulAut.conj : S →* MulAut S))
    (original_lower_normalized M phi hstable) f horder (MulAut.conj n) ⟨n, hn, rfl⟩ hpower

include hnonabelian hM hstable horder hn hpower hgen in
theorem original_aut_geometry :
    MatchedPairGeometry (innerAutomorphisms S)
      (carrier (M.map (MulAut.conj : S →* MulAut S)) phi) :=
  E8RealOddOriginalPrescribedActorR50.original_geometry
    (innerAutomorphisms S) (M.map (MulAut.conj : S →* MulAut S)) phi
    (original_lower_normalized M phi hstable) f horder (MulAut.conj n) ⟨n, hn, rfl⟩ hpower
    hgen (original_inner_lower_proper hnonabelian M hM)
    (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.2

include hnonabelian hM hstable horder hn hpower hgen in
theorem original_given_outer_geometry (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S)) :
    MatchedPairGeometry ((innerAutomorphisms S).subgroupOf
      (quotientPreimage (innerAutomorphisms S) E0))
      ((carrier (M.map (MulAut.conj : S →* MulAut S)) phi).subgroupOf
        (quotientPreimage (innerAutomorphisms S) E0)) :=
  E8RealOddOriginalPrescribedActorR50.original_prescribed_geometry
    (innerAutomorphisms S) (M.map (MulAut.conj : S →* MulAut S)) phi E0
    (original_lower_normalized M phi hstable) f horder (MulAut.conj n) ⟨n, hn, rfl⟩ hpower
    hgen (original_inner_lower_proper hnonabelian M hM)
    (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.2

def original_given_outer_quotient (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S)) :
    ((carrier (M.map (MulAut.conj : S →* MulAut S)) phi).subgroupOf
      (quotientPreimage (innerAutomorphisms S) E0) ⧸
      ((innerAutomorphisms S).subgroupOf (quotientPreimage (innerAutomorphisms S) E0)).subgroupOf
        ((carrier (M.map (MulAut.conj : S →* MulAut S)) phi).subgroupOf
          (quotientPreimage (innerAutomorphisms S) E0))) ≃* E0 :=
  E8RealOddOriginalPrescribedActorR50.original_prescribed_lower_quotient
    (innerAutomorphisms S) (M.map (MulAut.conj : S →* MulAut S)) phi E0 hgen

set_option pp.maxSteps 20000 in
#check original_conjugation_covariance
set_option pp.maxSteps 20000 in
#check original_lower_normalized
set_option pp.maxSteps 20000 in
#check original_inner_lower_proper
set_option pp.maxSteps 20000 in
#check original_inner_intersection
set_option pp.maxSteps 20000 in
#check original_aut_geometry
set_option pp.maxSteps 20000 in
#check original_given_outer_geometry
set_option pp.maxSteps 20000 in
#check original_given_outer_quotient
end Feit.E8RealOddOriginalAutGeometryR50

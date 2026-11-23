import Mathlib.Algebra.Group.Subgroup.Basic

/-! Every original representative preserving the same torus and permuting
the same root subgroups normalizes their generated group. The original
connected group/root-generation and root-covariance dictionaries remain
precise source applications; no normalizer membership is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8A4OriginalRootNormalizerR50

theorem original_root_family_map {G R : Type*} [Group G]
    (U : R → Subgroup G) (g : G) (p : R ≃ R)
    (hroot : ∀ r, (U r).map (MulAut.conj g).toMonoidHom = U (p r)) :
    (⨆ r, U r).map (MulAut.conj g).toMonoidHom = ⨆ r, U r := by
  rw [Subgroup.map_iSup]
  simp_rw [hroot]
  apply le_antisymm
  · apply iSup_le
    intro r
    exact le_iSup U (p r)
  · apply iSup_le
    intro r
    simpa only [p.apply_symm_apply] using
      (le_iSup (fun s => U (p s)) (p.symm r))

/-- Root covariance and generation derive membership for this same g. -/
theorem original_representative_normalizes {G R : Type*} [Group G]
    (X T : Subgroup G) (U : R → Subgroup G)
    (hX : X = T ⊔ ⨆ r, U r) (g : G)
    (hT : g ∈ Subgroup.normalizer (T : Set G)) (p : R ≃ R)
    (hroot : ∀ r, (U r).map (MulAut.conj g).toMonoidHom = U (p r)) :
    g ∈ Subgroup.normalizer (X : Set G) := by
  have hTm : T.map (MulAut.conj g).toMonoidHom = T :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hT
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change X.map (MulAut.conj g).toMonoidHom = X
  rw [hX, Subgroup.map_sup, original_root_family_map U g p hroot, hTm]

set_option pp.maxSteps 20000 in
#check original_root_family_map
set_option pp.maxSteps 20000 in
#check original_representative_normalizes
end Feit.E8A4OriginalRootNormalizerR50

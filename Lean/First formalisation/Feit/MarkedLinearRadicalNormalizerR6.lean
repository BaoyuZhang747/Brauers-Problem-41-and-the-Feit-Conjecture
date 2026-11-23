import Feit.MarkedLinearRadicalFixedSpacesR6

/-! The actual normalizer of the marked linear unipotent radical.  It is
proved from its recovered coordinate flag, including v=0.  This does not yet
identify the p-core of the parabolic or the normalizer of the parabolic. -/

noncomputable section
namespace Feit.MarkedLinearRadicalNormalizerR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearRadicalFixedSpacesR6

variable (K : Type*) [Field K] (l v : ℕ)

def act (g : ambient K l v) (x : Index l v → K) : Index l v → K := g.val *ᵥ x

@[simp] theorem act_mul (g h : ambient K l v) (x : Index l v → K) :
    act K l v (g * h) x = act K l v g (act K l v h x) := by
  simp [act, Matrix.mulVec_mulVec]

@[simp] theorem act_sub (g : ambient K l v) (x y : Index l v → K) :
    act K l v g (x - y) = act K l v g x - act K l v g y := Matrix.mulVec_sub _ _ _

theorem conjugate_action (g u : ambient K l v) (x : Index l v → K) :
    act K l v u (act K l v g x) = act K l v g (act K l v (g⁻¹ * u * g) x) := by
  rw [← act_mul, ← act_mul]
  congr 1
  group

theorem normalizer_preserves_first (hl : 0 < l) (g : ambient K l v)
    (hg : g ∈ Subgroup.normalizer (unipotentRadical K l v))
    (x : Index l v → K) (hx : x ∈ firstSpace K l v) :
    act K l v g x ∈ firstSpace K l v := by
  apply (fixed_iff_first K l v hl _).mp
  intro u hu
  have hconj := (Subgroup.mem_normalizer_iff''.mp hg u).mp hu
  change act K l v u (act K l v g x) = act K l v g x
  rw [conjugate_action]
  exact congrArg (act K l v g) (radical_fixes_first K l v _ hconj x hx)

theorem normalizer_preserves_middle (hl : 0 < l) (hv : 0 < v) (g : ambient K l v)
    (hg : g ∈ Subgroup.normalizer (unipotentRadical K l v))
    (x : Index l v → K) (hx : x ∈ firstMiddleSpace K l v) :
    act K l v g x ∈ firstMiddleSpace K l v := by
  apply (quotient_fixed_iff_middle K l v hv _).mp
  intro u hu
  have hconj := (Subgroup.mem_normalizer_iff''.mp hg u).mp hu
  have hd := radical_middle_displacement K l v _ hconj x hx
  have he := normalizer_preserves_first K l v hl g hg _ hd
  change act K l v u (act K l v g x) - act K l v g x ∈ firstSpace K l v
  rw [conjugate_action, ← act_sub]
  exact he

theorem parabolic_le_radicalNormalizer :
    parabolic K l v ≤ Subgroup.normalizer (unipotentRadical K l v) := by
  have h := Subgroup.le_normalizer_map (H := radicalInParabolic K l v) (parabolic K l v).subtype
  rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

theorem radicalNormalizer_eq_parabolic (hl : 0 < l) :
    Subgroup.normalizer (unipotentRadical K l v) = parabolic K l v := by
  apply le_antisymm _ (parabolic_le_radicalNormalizer K l v)
  intro g hg
  apply (mem_parabolic_iff_flag K l v g).mpr
  constructor
  · exact normalizer_preserves_first K l v hl g hg
  · by_cases hv : v = 0
    · subst v
      rw [← empty_middle_flag K l]
      exact normalizer_preserves_first K l 0 hl g hg
    · exact normalizer_preserves_middle K l v hl (Nat.pos_of_ne_zero hv) g hg

def specialRadical : Subgroup (Matrix.SpecialLinearGroup (Index l v) K) :=
  (unipotentRadical K l v).comap Matrix.SpecialLinearGroup.toGL

theorem specialRadical_normalizer (hl : 0 < l) :
    Subgroup.normalizer (specialRadical K l v) = specialParabolic K l v := by
  change Subgroup.normalizer (↑((unipotentRadical K l v).comap Matrix.SpecialLinearGroup.toGL) :
    Set (Matrix.SpecialLinearGroup (Index l v) K)) = specialParabolic K l v
  rw [← Subgroup.comap_normalizer_eq_of_le_range (unipotentRadical_le_specialImage K l v),
    radicalNormalizer_eq_parabolic K l v hl]
  rfl

end Feit.MarkedLinearRadicalNormalizerR6

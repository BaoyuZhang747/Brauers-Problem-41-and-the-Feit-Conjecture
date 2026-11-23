import Feit.MarkedUnitaryRadicalFixedSpaceR6
import Feit.MarkedLinearRadicalNormalizerR6

/-! Recover the actual marked unitary parabolic as the unitary normalizer
of its radical. The statement includes an empty middle space. -/

noncomputable section
namespace Feit.MarkedUnitaryRadicalNormalizerR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryParabolicProjectionR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryRadicalFixedSpaceR6
open MarkedLinearRadicalNormalizerR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

def radicalInGU : Subgroup (hyperbolicGU F K hquad l v) :=
  (unipotentRadical F K hquad l v).comap (hyperbolicGU F K hquad l v).subtype

def parabolicInGU : Subgroup (hyperbolicGU F K hquad l v) :=
  (MarkedUnitaryFlagR6.parabolic F K hquad l v).comap (hyperbolicGU F K hquad l v).subtype

theorem radical_le_unitary : unipotentRadical F K hquad l v ≤ hyperbolicGU F K hquad l v := by
  rw [unipotentRadical_eq_inter]
  exact inf_le_right

theorem parabolic_le_radicalNormalizer :
    MarkedUnitaryFlagR6.parabolic F K hquad l v ≤
      Subgroup.normalizer (unipotentRadical F K hquad l v) := by
  have h := Subgroup.le_normalizer_map (H := radicalInParabolic F K hquad l v)
    (MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype
  rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

theorem normalizer_preserves_first (hl : 0 < l) (g : ambient K l v)
    (hg : g ∈ Subgroup.normalizer (unipotentRadical F K hquad l v))
    (x : Index l v → K) (hx : x ∈ firstSpace K l v) :
    g.val *ᵥ x ∈ firstSpace K l v := by
  apply (fixed_iff_first F K hquad l v hl _).mp
  intro u hu
  have hconj := (Subgroup.mem_normalizer_iff''.mp hg u).mp hu
  change act K l v u (act K l v g x) = act K l v g x
  rw [conjugate_action]
  exact congrArg (act K l v g) (radical_fixes_first F K hquad l v _ hconj x hx)

theorem ambient_normalizer_inter (hl : 0 < l) :
    Subgroup.normalizer (unipotentRadical F K hquad l v) ⊓ hyperbolicGU F K hquad l v =
      MarkedUnitaryFlagR6.parabolic F K hquad l v := by
  apply le_antisymm
  · intro g hg
    apply (MarkedUnitaryFlagR6.mem_parabolic_iff F K hquad l v ⟨g,hg.2⟩).mpr
    exact normalizer_preserves_first F K hquad l v hl g hg.1
  · intro g hg
    exact ⟨parabolic_le_radicalNormalizer F K hquad l v hg, hg.2⟩

theorem radicalInGU_normalizer (hl : 0 < l) :
    Subgroup.normalizer (radicalInGU F K hquad l v) = parabolicInGU F K hquad l v := by
  have hr : unipotentRadical F K hquad l v ≤ (hyperbolicGU F K hquad l v).subtype.range := by
    rw [Subgroup.range_subtype]
    exact radical_le_unitary F K hquad l v
  change Subgroup.normalizer (↑((unipotentRadical F K hquad l v).comap
    (hyperbolicGU F K hquad l v).subtype) : Set (hyperbolicGU F K hquad l v)) = _
  rw [← Subgroup.comap_normalizer_eq_of_le_range hr]
  ext g
  change g.val ∈ Subgroup.normalizer (unipotentRadical F K hquad l v) ↔
    g.val ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v
  have he := congrArg (fun H : Subgroup (ambient K l v) => g.val ∈ H)
    (ambient_normalizer_inter F K hquad l v hl)
  simpa [parabolicInGU, g.property] using he

end Feit.MarkedUnitaryRadicalNormalizerR6

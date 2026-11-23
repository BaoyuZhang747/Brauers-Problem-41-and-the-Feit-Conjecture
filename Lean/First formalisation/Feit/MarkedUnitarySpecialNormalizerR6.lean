import Feit.MarkedUnitaryInternalParabolicR6
import Feit.MarkedUnitaryParabolicProperR6
import Feit.MarkedUnitaryParabolicNormalizerR6

/-! The actual determinant-one marked parabolic is proper and self-normalizing,
both in the constructed hyperbolic SU and after the proved isometry to standard
SU. The normalizer theorem is transported from the computed actual radical. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitarySpecialNormalizerR6
open MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitarySpecialKernelR6 MarkedUnitaryParabolicNormalizerR6
open CenteredStandardSpecialUnitaryR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

def specialParabolic : Subgroup (special F K hquad l v) :=
  (MarkedUnitaryFlagR6.parabolic F K hquad l v).comap (specialAmbientInclusion F K hquad l v)

theorem specialParabolic_eq_range : specialParabolic F K hquad l v=
    (parabolicToSpecial F K hquad l v).range :=
  (parabolicToSpecial_range F K hquad l v).symm

theorem specialParabolic_eq_image_comap : specialParabolic F K hquad l v=
    (specialParabolicImage F K hquad l v).comap (specialAmbientInclusion F K hquad l v) := by
  ext g
  change g.val.val∈MarkedUnitaryFlagR6.parabolic F K hquad l v ↔
    g.val.val∈specialParabolicImage F K hquad l v
  rw [mem_specialParabolicImage]
  simp only [(mem_special_iff F K hquad l v g.val).mp g.property,and_true]

theorem specialParabolicImage_le_range : specialParabolicImage F K hquad l v ≤
    (specialAmbientInclusion F K hquad l v).range := by
  rintro g ⟨x,rfl⟩
  exact ⟨parabolicToSpecial F K hquad l v x,rfl⟩

theorem specialParabolic_ne_top (hl : 0<l) : specialParabolic F K hquad l v≠⊤ := by
  intro he
  let g : hyperbolicGU F K hquad l v :=
    ⟨formUnit K l v,MarkedUnitaryParabolicProperR6.formUnit_mem_unitary F K hquad l v⟩
  obtain ⟨s,t,hg⟩ := MarkedUnitaryDeterminantSurjectionR6.exists_special_levi F K hquad l v hl g
  have hs : s.val.val∈MarkedUnitaryFlagR6.parabolic F K hquad l v := by
    have hm : s∈specialParabolic F K hquad l v := by rw [he]; trivial
    exact hm
  have ht : t.val∈MarkedUnitaryFlagR6.parabolic F K hquad l v :=
    MarkedUnitaryFlagR6.diagonalLevi_le_parabolic F K hquad l v t.property
  have heq : formUnit K l v=s.val.val*t.val := congrArg (hyperbolicGU F K hquad l v).subtype hg
  apply MarkedUnitaryParabolicProperR6.formUnit_not_mem_parabolic F K hquad l v hl
  rw [heq]
  exact (MarkedUnitaryFlagR6.parabolic F K hquad l v).mul_mem hs ht

def standardSpecialParabolic : Subgroup (standardSU F K hquad (2*l+v)) :=
  (specialParabolic F K hquad l v).map (specialEquiv F K hquad l v).toMonoidHom

theorem standardSpecialParabolic_ne_top (hl : 0<l) : standardSpecialParabolic F K hquad l v≠⊤ := by
  intro he
  apply specialParabolic_ne_top F K hquad l v hl
  apply Subgroup.map_injective (specialEquiv F K hquad l v).injective
  change standardSpecialParabolic F K hquad l v=Subgroup.map (specialEquiv F K hquad l v).toMonoidHom ⊤
  rw [he]
  exact (Subgroup.map_top_of_surjective (specialEquiv F K hquad l v).toMonoidHom
    (specialEquiv F K hquad l v).surjective).symm

variable (p : ℕ) [Fact p.Prime] [CharP F p]

include p in
theorem specialParabolic_self_normalizing (hl : 0<l) :
    Subgroup.normalizer (specialParabolic F K hquad l v)=specialParabolic F K hquad l v := by
  conv_lhs => rw [specialParabolic_eq_image_comap]
  rw [← Subgroup.comap_normalizer_eq_of_le_range (specialParabolicImage_le_range F K hquad l v)]
  ext g
  change g.val.val∈Subgroup.normalizer (specialParabolicImage F K hquad l v) ↔
    g.val.val∈MarkedUnitaryFlagR6.parabolic F K hquad l v
  have he := congrArg (fun H : Subgroup (ambient K l v) => g.val.val∈H)
    (specialImage_ambient_normalizer_inter F K hquad l v p hl)
  simpa [g.val.property] using he

include p in
theorem whole_special_center_le (hl : 0<l) :
    Subgroup.center (special F K hquad l v) ≤ specialParabolic F K hquad l v := by
  rw [← specialParabolic_self_normalizing F K hquad l v p hl]
  exact Subgroup.center_le_normalizer _

include p in
theorem standardSpecialParabolic_self_normalizing (hl : 0<l) :
    Subgroup.normalizer (standardSpecialParabolic F K hquad l v)=standardSpecialParabolic F K hquad l v := by
  unfold standardSpecialParabolic
  have he := Subgroup.map_normalizer_eq_of_bijective (specialParabolic F K hquad l v)
    (f := (specialEquiv F K hquad l v).toMonoidHom) (specialEquiv F K hquad l v).bijective
  rw [specialParabolic_self_normalizing F K hquad l v p hl] at he
  exact he.symm

include p in
theorem whole_standard_special_center_le (hl : 0<l) :
    Subgroup.center (standardSU F K hquad (2*l+v)) ≤ standardSpecialParabolic F K hquad l v := by
  rw [← standardSpecialParabolic_self_normalizing F K hquad l v p hl]
  exact Subgroup.center_le_normalizer _

end Feit.MarkedUnitarySpecialNormalizerR6

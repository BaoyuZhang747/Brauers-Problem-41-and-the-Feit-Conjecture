import Feit.MarkedUnitaryParabolicSupplementR6

/-! Transport of the already computed determinant-one parabolic normalizer
through the constructed hyperbolic-to-standard unitary isometry. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryStandardNormalizerR6
open MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryDeterminantR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryParabolicNormalizerR6 MarkedUnitaryParabolicSupplementR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

def hyperbolicSpecialImage : Subgroup (hyperbolicGU F K hquad l v) :=
  (specialParabolic F K hquad l v).map (special F K hquad l v).subtype

theorem hyperbolicSpecialImage_eq : hyperbolicSpecialImage F K hquad l v=
    (specialParabolicImage F K hquad l v).comap (hyperbolicGU F K hquad l v).subtype := by
  ext g
  change g∈(specialParabolic F K hquad l v).map (special F K hquad l v).subtype ↔
    g.val∈specialParabolicImage F K hquad l v
  rw [mem_specialParabolicImage]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨hs,(mem_special_iff F K hquad l v s.val).mp s.property⟩
  · rintro ⟨hp,hd⟩
    exact ⟨⟨g,(mem_special_iff F K hquad l v g).mpr hd⟩,hp,rfl⟩

theorem standardSpecialImage_eq :
    (standardSpecialParabolic F K hquad l v).map (toGU F K hquad (2*l+v))=
      (hyperbolicSpecialImage F K hquad l v).map (standardEquiv F K hquad l v).toMonoidHom := by
  unfold standardSpecialParabolic hyperbolicSpecialImage
  rw [Subgroup.map_map,Subgroup.map_map]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP F p]

include p in
theorem hyperbolicSpecialImage_normalizer (hl : 0<l) :
    Subgroup.normalizer (hyperbolicSpecialImage F K hquad l v)=
      MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v := by
  have hr : specialParabolicImage F K hquad l v ≤
      (hyperbolicGU F K hquad l v).subtype.range := by
    rw [Subgroup.range_subtype]
    intro g hg
    exact ((mem_specialParabolicImage F K hquad l v g).mp hg).1.2
  rw [hyperbolicSpecialImage_eq,← Subgroup.comap_normalizer_eq_of_le_range hr]
  ext g
  change g.val∈Subgroup.normalizer (specialParabolicImage F K hquad l v) ↔
    g.val∈MarkedUnitaryFlagR6.parabolic F K hquad l v
  have he := congrArg (fun H : Subgroup (ambient K l v) => g.val∈H)
    (specialImage_ambient_normalizer_inter F K hquad l v p hl)
  simpa [g.property] using he

include p in
theorem standardSpecialImage_normalizer (hl : 0<l) :
    Subgroup.normalizer ((standardSpecialParabolic F K hquad l v).map
      (toGU F K hquad (2*l+v)))=standardParabolic F K hquad l v := by
  rw [standardSpecialImage_eq]
  have he := Subgroup.map_normalizer_eq_of_bijective (hyperbolicSpecialImage F K hquad l v)
    (f := (standardEquiv F K hquad l v).toMonoidHom) (standardEquiv F K hquad l v).bijective
  rw [hyperbolicSpecialImage_normalizer F K hquad l v p hl] at he
  exact he.symm

end Feit.MarkedUnitaryStandardNormalizerR6

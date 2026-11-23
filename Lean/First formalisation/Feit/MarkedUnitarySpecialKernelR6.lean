import Feit.MarkedUnitarySpecialProjectionR6

/-! Restriction to determinant one retains exactly the original marked
unipotent radical. The lower parabolic and Levi are identified by their
literal images in the actual determinant-one unitary subgroup. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitarySpecialKernelR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitarySpecialProjectionR6 MarkedUnitaryParabolicProjectionR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem parabolicSpecial_eq_comap : parabolicSpecial F K hquad l v=
    (special F K hquad l v).comap (parabolicInclusion F K hquad l v) := rfl

theorem radical_le_parabolicSpecial : radicalInParabolic F K hquad l v ≤
    parabolicSpecial F K hquad l v := by
  intro g hg
  change parabolicDet F K hquad l v g=1
  rw [← determinant_projection]
  change leviProjection F K hquad l v g=1 at hg
  rw [hg,map_one]

theorem specialProjection_kernel : (specialProjection F K hquad l v).ker=
    (radicalInParabolic F K hquad l v).comap (parabolicSpecial F K hquad l v).subtype := by
  ext g
  change specialProjection F K hquad l v g=1 ↔ leviProjection F K hquad l v g.val=1
  exact Subtype.ext_iff

theorem specialProjection_kernel_map :
    (specialProjection F K hquad l v).ker.map (parabolicSpecial F K hquad l v).subtype=
      radicalInParabolic F K hquad l v := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (congrArg (fun x : leviSpecial F K hquad l v => x.val) hx)
  · intro hg
    refine ⟨⟨g,radical_le_parabolicSpecial F K hquad l v hg⟩,?_,rfl⟩
    apply Subtype.ext
    exact hg

def specialAmbientInclusion : special F K hquad l v →* ambient K l v :=
  (hyperbolicGU F K hquad l v).subtype.comp (special F K hquad l v).subtype

def parabolicToSpecial : parabolicSpecial F K hquad l v →* special F K hquad l v :=
  ((parabolicInclusion F K hquad l v).comp (parabolicSpecial F K hquad l v).subtype).codRestrict _
    (fun g => g.property)

theorem parabolicToSpecial_value (g : parabolicSpecial F K hquad l v) :
    specialAmbientInclusion F K hquad l v (parabolicToSpecial F K hquad l v g)=g.val.val := rfl

theorem parabolicToSpecial_injective : Function.Injective (parabolicToSpecial F K hquad l v) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (specialAmbientInclusion F K hquad l v) he

theorem parabolicToSpecial_range : (parabolicToSpecial F K hquad l v).range=
    (MarkedUnitaryFlagR6.parabolic F K hquad l v).comap (specialAmbientInclusion F K hquad l v) := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact x.val.property
  · intro hg
    let x : MarkedUnitaryFlagR6.parabolic F K hquad l v := ⟨g.val.val,hg⟩
    have hx : x∈parabolicSpecial F K hquad l v := g.property
    refine ⟨⟨x,hx⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

def leviToSpecial : leviSpecial F K hquad l v →* special F K hquad l v :=
  ((MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v).comp
    (leviSpecial F K hquad l v).subtype).codRestrict _ (fun g => g.property)

theorem leviToSpecial_value (g : leviSpecial F K hquad l v) :
    specialAmbientInclusion F K hquad l v (leviToSpecial F K hquad l v g)=g.val.val := rfl

theorem leviToSpecial_injective : Function.Injective (leviToSpecial F K hquad l v) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (specialAmbientInclusion F K hquad l v) he

theorem leviToSpecial_range : (leviToSpecial F K hquad l v).range=
    (unitaryLevi F K hquad l v).comap (specialAmbientInclusion F K hquad l v) := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact x.val.property
  · intro hg
    let x : unitaryLevi F K hquad l v := ⟨g.val.val,hg⟩
    have hx : x∈leviSpecial F K hquad l v := g.property
    refine ⟨⟨x,hx⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem levi_section_square (g : leviSpecial F K hquad l v) :
    parabolicToSpecial F K hquad l v (specialLeviInclusion F K hquad l v g)=
      leviToSpecial F K hquad l v g := rfl

theorem unipotentRadical_le_special_image : unipotentRadical F K hquad l v ≤
    (specialAmbientInclusion F K hquad l v).range := by
  rintro g ⟨x,hx,rfl⟩
  exact ⟨parabolicToSpecial F K hquad l v ⟨x,radical_le_parabolicSpecial F K hquad l v hx⟩,rfl⟩

theorem specialProjection_kernel_ambient_image :
    (specialProjection F K hquad l v).ker.map
      ((specialAmbientInclusion F K hquad l v).comp (parabolicToSpecial F K hquad l v))=
      unipotentRadical F K hquad l v := by
  change (specialProjection F K hquad l v).ker.map
    ((MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype.comp
      (parabolicSpecial F K hquad l v).subtype)=_
  rw [← Subgroup.map_map,specialProjection_kernel_map]
  rfl

theorem specialProjection_kernel_special_image :
    (specialProjection F K hquad l v).ker.map (parabolicToSpecial F K hquad l v)=
      (unipotentRadical F K hquad l v).comap (specialAmbientInclusion F K hquad l v) := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,congrArg (fun y : leviSpecial F K hquad l v => y.val) hx,rfl⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨⟨x,radical_le_parabolicSpecial F K hquad l v hx⟩,?_,?_⟩
    · apply Subtype.ext
      exact hx
    · apply Subtype.ext
      apply Subtype.ext
      exact he

end Feit.MarkedUnitarySpecialKernelR6

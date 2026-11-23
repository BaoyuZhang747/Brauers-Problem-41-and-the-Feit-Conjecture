import Feit.MarkedUnitaryFlagR6
import Feit.MarkedLinearParabolicProjectionR6

/-! The literal diagonal projection of the marked unitary flag stabilizer
lands in its paired Levi. Its actual kernel has identity diagonal blocks. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryParabolicProjectionR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 QuadraticFiniteFieldTraceOneR2
open MatrixPermutationConjugationR3 MatrixGraphFrobeniusR3
open FiniteUnitaryFixedMatricesR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem twisted_entry (g : ambient K l v) (i j : Index l v) :
    (twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g).val i j=
      sigma F K hquad (g.inv ((reversal l v) j) ((reversal l v) i)) := by
  rw [twisted_apply]
  change ((formUnit K l v)⁻¹ * pairedAuto F K hquad (Index l v) g * formUnit K l v).val i j=_
  rw [formUnit_inv]
  have he := reindex_units_eq_conjugation K (reversal l v) (pairedAuto F K hquad (Index l v) g)
  change Units.mapEquiv (Matrix.reindexRingEquiv K (reversal l v)).toMulEquiv
    (pairedAuto F K hquad (Index l v) g)=formUnit K l v *
      pairedAuto F K hquad (Index l v) g * (formUnit K l v)⁻¹ at he
  rw [formUnit_inv] at he
  rw [← he]
  rfl

def linearInclusion : MarkedUnitaryFlagR6.parabolic F K hquad l v →*
    MarkedLinearParabolicGeometryR6.parabolic K l v := Subgroup.inclusion inf_le_left

theorem projection_unitary (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    (MarkedLinearParabolicProjectionR6.leviProjection K l v (linearInclusion F K hquad l v g)).val∈
      hyperbolicGU F K hquad l v := by
  change twisted (sigma F K hquad).toRingEquiv (formUnit K l v)
    (MarkedLinearParabolicProjectionR6.leviProjection K l v (linearInclusion F K hquad l v g)).val=_
  apply Units.ext
  ext i j
  rw [twisted_entry]
  have hg : twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g.val=g.val := g.property.2
  have he := congrArg (fun x : ambient K l v => x.val i j) hg
  rw [twisted_entry] at he
  change sigma F K hquad
      (MarkedLinearParabolicProjectionR6.diagonalPart K l v g.val.inv ((reversal l v) j) ((reversal l v) i))=
    MarkedLinearParabolicProjectionR6.diagonalPart K l v g.val.val i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [MarkedLinearParabolicProjectionR6.diagonalPart,block,reversal,-sigma_apply] at *
  all_goals exact he

def leviProjection : MarkedUnitaryFlagR6.parabolic F K hquad l v →* unitaryLevi F K hquad l v where
  toFun g := ⟨(MarkedLinearParabolicProjectionR6.leviProjection K l v (linearInclusion F K hquad l v g)).val,
    (MarkedLinearParabolicProjectionR6.leviProjection K l v (linearInclusion F K hquad l v g)).property,
    projection_unitary F K hquad l v g⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg (fun x : levi K l v => x.val)
      (((MarkedLinearParabolicProjectionR6.leviProjection K l v).comp (linearInclusion F K hquad l v)).map_one)
  map_mul' g h := by
    apply Subtype.ext
    exact congrArg (fun x : levi K l v => x.val)
      (((MarkedLinearParabolicProjectionR6.leviProjection K l v).comp (linearInclusion F K hquad l v)).map_mul g h)

theorem leviProjection_val (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    (leviProjection F K hquad l v g).val.val=
      MarkedLinearParabolicProjectionR6.diagonalPart K l v g.val.val := rfl

def leviInclusion : unitaryLevi F K hquad l v →* MarkedUnitaryFlagR6.parabolic F K hquad l v :=
  Subgroup.inclusion (MarkedUnitaryFlagR6.diagonalLevi_le_parabolic F K hquad l v)

theorem leviProjection_inclusion (g : unitaryLevi F K hquad l v) :
    leviProjection F K hquad l v (leviInclusion F K hquad l v g)=g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (if block l v i=block l v j then g.val.val i j else 0)=g.val.val i j
  by_cases hij : block l v i=block l v j
  · simp [hij]
  · simp [hij,(mem_levi_iff K l v g.val).mp g.property.1 i j hij]

theorem leviProjection_surjective : Function.Surjective (leviProjection F K hquad l v) :=
  fun g => ⟨leviInclusion F K hquad l v g,leviProjection_inclusion F K hquad l v g⟩

def radicalInParabolic : Subgroup (MarkedUnitaryFlagR6.parabolic F K hquad l v) :=
  (leviProjection F K hquad l v).ker

instance radicalInParabolic_normal : (radicalInParabolic F K hquad l v).Normal := by
  unfold radicalInParabolic
  infer_instance

def unipotentRadical : Subgroup (ambient K l v) :=
  (radicalInParabolic F K hquad l v).map (MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype

theorem mem_radicalInParabolic_iff (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    g∈radicalInParabolic F K hquad l v ↔
      MarkedLinearParabolicProjectionR6.diagonalPart K l v g.val.val=1 := by
  constructor
  · intro hg
    exact congrArg (fun x : unitaryLevi F K hquad l v => x.val.val) hg
  · intro hg
    apply Subtype.ext
    exact Units.ext hg

theorem mem_unipotentRadical_iff (g : ambient K l v) :
    g∈unipotentRadical F K hquad l v ↔
      g∈MarkedUnitaryFlagR6.parabolic F K hquad l v ∧
        MarkedLinearParabolicProjectionR6.diagonalPart K l v g.val=1 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.property,(mem_radicalInParabolic_iff F K hquad l v u).mp hu⟩
  · rintro ⟨hp,hu⟩
    exact ⟨⟨g,hp⟩,(mem_radicalInParabolic_iff F K hquad l v ⟨g,hp⟩).mpr hu,rfl⟩

theorem unipotentRadical_eq_inter : unipotentRadical F K hquad l v=
    MarkedLinearParabolicProjectionR6.unipotentRadical K l v ⊓ hyperbolicGU F K hquad l v := by
  ext g
  rw [mem_unipotentRadical_iff,Subgroup.mem_inf,
    MarkedLinearParabolicProjectionR6.mem_unipotentRadical_iff]
  change (g∈MarkedLinearParabolicGeometryR6.parabolic K l v ∧ g∈hyperbolicGU F K hquad l v) ∧ _ ↔ _
  tauto

theorem exists_levi_radical_factor (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    ∃ (t : unitaryLevi F K hquad l v) (u : radicalInParabolic F K hquad l v), g.val=t.val*u.val.val := by
  let t := leviProjection F K hquad l v g
  let u := (leviInclusion F K hquad l v t)⁻¹*g
  have hu : u∈radicalInParabolic F K hquad l v := by
    change leviProjection F K hquad l v ((leviInclusion F K hquad l v t)⁻¹*g)=1
    rw [map_mul,map_inv,leviProjection_inclusion]
    exact inv_mul_cancel _
  refine ⟨t,⟨u,hu⟩,?_⟩
  change g.val=t.val*(t.val⁻¹*g.val)
  group

end Feit.MarkedUnitaryParabolicProjectionR6

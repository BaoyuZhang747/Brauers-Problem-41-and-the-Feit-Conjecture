import Feit.MarkedUnitaryHyperbolicFormR6

/-! The rational marked unitary Levi has one unrestricted general-linear
outside factor over the quadratic field, and the genuine middle unitary
factor. The other outside block is forced by inverse conjugate transpose. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryLeviFactorsR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6
open MarkedUnitaryHyperbolicFormR6 MatrixGraphFrobeniusR3
open MatrixPermutationConjugationR3 QuadraticFiniteFieldTraceOneR2
open FiniteUnitaryFixedMatricesR3 CenteredStandardUnitaryGroupR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

def pairedAuto (I : Type*) [Fintype I] [DecidableEq I] : (Matrix I I K)ˣ ≃* (Matrix I I K)ˣ :=
  (coefficients (sigma F K hquad).toRingEquiv).trans inverseTranspose

theorem pairedAuto_twice (I : Type*) [Fintype I] [DecidableEq I] (g : (Matrix I I K)ˣ) :
    pairedAuto F K hquad I (pairedAuto F K hquad I g)=g := by
  apply Units.ext
  ext i j
  exact sigma_involutive F K hquad (g.val i j)

variable (l v : ℕ)

theorem formUnit_inv : (formUnit K l v)⁻¹=formUnit K l v := by
  apply Units.ext
  ext i j
  rw [formUnit,permutationUnit_inv_apply,permutationUnit_apply]
  rfl

theorem assemble_reversal (g : Factors K l v) :
    (formUnit K l v)⁻¹ * assembleUnit K l v g * formUnit K l v=
      assembleUnit K l v (g.2.2,g.2.1,g.1) := by
  have he := reindex_units_eq_conjugation K (reversal l v) (assembleUnit K l v g)
  change Units.mapEquiv (Matrix.reindexRingEquiv K (reversal l v)).toMulEquiv
    (assembleUnit K l v g)=formUnit K l v * assembleUnit K l v g * (formUnit K l v)⁻¹ at he
  rw [formUnit_inv] at he
  rw [formUnit_inv,← he]
  apply Units.ext
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

theorem pairedAuto_assemble (g : Factors K l v) :
    pairedAuto F K hquad (Index l v) (assembleUnit K l v g)=
      assembleUnit K l v (pairedAuto F K hquad (Fin l) g.1,
        pairedAuto F K hquad (Fin v) g.2.1,pairedAuto F K hquad (Fin l) g.2.2) := by
  apply Units.ext
  change ((assemble K l v g.1.inv g.2.1.inv g.2.2.inv).map (sigma F K hquad)).transpose=
    assemble K l v (g.1.inv.map (sigma F K hquad)).transpose
      (g.2.1.inv.map (sigma F K hquad)).transpose (g.2.2.inv.map (sigma F K hquad)).transpose
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | rfl | exact map_zero (sigma F K hquad)

theorem twisted_assemble (g : Factors K l v) :
    twisted (sigma F K hquad).toRingEquiv (formUnit K l v) (assembleUnit K l v g)=
      assembleUnit K l v (pairedAuto F K hquad (Fin l) g.2.2,
        pairedAuto F K hquad (Fin v) g.2.1,pairedAuto F K hquad (Fin l) g.1) := by
  rw [twisted_apply]
  change (formUnit K l v)⁻¹ * pairedAuto F K hquad (Index l v) (assembleUnit K l v g) *
    formUnit K l v=_
  rw [pairedAuto_assemble,assemble_reversal]

theorem assembleUnit_injective : Function.Injective (assembleUnit K l v) := by
  intro g h he
  have hh : assembleHom K l v g=assembleHom K l v h := Subtype.ext he
  have hf := congrArg (factorsHom K l v) hh
  simpa only [factors_assemble] using hf

theorem mem_assemble_iff (g : Factors K l v) :
    assembleUnit K l v g ∈ hyperbolicGU F K hquad l v ↔
      g.2.2=pairedAuto F K hquad (Fin l) g.1 ∧ g.2.1∈standardGU F K hquad v := by
  change twisted (sigma F K hquad).toRingEquiv (formUnit K l v) (assembleUnit K l v g)=
    assembleUnit K l v g ↔ _
  rw [twisted_assemble,(assembleUnit_injective K l v).eq_iff]
  have hm : g.2.1∈standardGU F K hquad v ↔ pairedAuto F K hquad (Fin v) g.2.1=g.2.1 := by
    change twisted (sigma F K hquad).toRingEquiv 1 g.2.1=g.2.1 ↔ _
    simp only [twisted_apply,inv_one,one_mul,mul_one]
    rfl
  rw [hm]
  constructor
  · intro he
    exact ⟨(congrArg (fun x : Factors K l v => x.2.2) he).symm,
      congrArg (fun x : Factors K l v => x.2.1) he⟩
  · rintro ⟨hc,hb⟩
    apply Prod.ext
    · rw [hc,pairedAuto_twice]
    · exact Prod.ext hb hc.symm

def unitaryLevi : Subgroup (ambient K l v) :=
  levi K l v ⊓ hyperbolicGU F K hquad l v

def linearLeviInclusion : unitaryLevi F K hquad l v →* levi K l v :=
  Subgroup.inclusion inf_le_left

theorem factors_conditions (g : unitaryLevi F K hquad l v) :
    (factorsHom K l v (linearLeviInclusion F K hquad l v g)).2.2=
      pairedAuto F K hquad (Fin l) (factorsHom K l v (linearLeviInclusion F K hquad l v g)).1 ∧
    (factorsHom K l v (linearLeviInclusion F K hquad l v g)).2.1∈standardGU F K hquad v := by
  apply (mem_assemble_iff F K hquad l v _).mp
  have he := congrArg Subtype.val (assemble_factors K l v (linearLeviInclusion F K hquad l v g))
  change assembleUnit K l v (factorsHom K l v (linearLeviInclusion F K hquad l v g))=g.val at he
  rw [he]
  exact g.property.2

def firstFactor : unitaryLevi F K hquad l v →* (Matrix (Fin l) (Fin l) K)ˣ :=
  (MonoidHom.fst _ _).comp ((factorsHom K l v).comp (linearLeviInclusion F K hquad l v))

def middleFactor : unitaryLevi F K hquad l v →* standardGU F K hquad v :=
  (((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (factorsHom K l v))).comp
    (linearLeviInclusion F K hquad l v)).codRestrict _ (fun g => (factors_conditions F K hquad l v g).2)

def pairedFactors : (Matrix (Fin l) (Fin l) K)ˣ × standardGU F K hquad v →* Factors K l v :=
  (MonoidHom.fst _ _).prod
    (((standardGU F K hquad v).subtype.comp (MonoidHom.snd _ _)).prod
      ((pairedAuto F K hquad (Fin l)).toMonoidHom.comp (MonoidHom.fst _ _)))

def inverseHom : (Matrix (Fin l) (Fin l) K)ˣ × standardGU F K hquad v →* unitaryLevi F K hquad l v where
  toFun g := ⟨assembleUnit K l v (pairedFactors F K hquad l v g),
    assembleUnit_mem K l v _,(mem_assemble_iff F K hquad l v _).mpr ⟨rfl,g.2.property⟩⟩
  map_one' := by
    apply Subtype.ext
    change assembleUnit K l v (pairedFactors F K hquad l v 1)=1
    rw [map_one]
    apply Units.ext
    exact assemble_one K l v
  map_mul' g h := by
    apply Subtype.ext
    change assembleUnit K l v (pairedFactors F K hquad l v (g*h))=
      assembleUnit K l v (pairedFactors F K hquad l v g)*assembleUnit K l v (pairedFactors F K hquad l v h)
    rw [map_mul]
    apply Units.ext
    exact (assemble_mul K l v _ _ _ _ _ _).symm

def leviEquiv : unitaryLevi F K hquad l v ≃*
    (Matrix (Fin l) (Fin l) K)ˣ × standardGU F K hquad v where
  toFun := (firstFactor F K hquad l v).prod (middleFactor F K hquad l v)
  invFun := inverseHom F K hquad l v
  left_inv g := by
    apply Subtype.ext
    have he := congrArg Subtype.val (assemble_factors K l v (linearLeviInclusion F K hquad l v g))
    change assembleUnit K l v (factorsHom K l v (linearLeviInclusion F K hquad l v g))=g.val at he
    change assembleUnit K l v _=g.val
    rw [← he]
    congr 1
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact (factors_conditions F K hquad l v g).1.symm
  right_inv g := by
    apply Prod.ext
    · apply Units.ext; rfl
    · apply Subtype.ext; apply Units.ext; rfl
  map_mul' := map_mul ((firstFactor F K hquad l v).prod (middleFactor F K hquad l v))

theorem leviEquiv_first (g : unitaryLevi F K hquad l v) (i j : Fin l) :
    (leviEquiv F K hquad l v g).1.val i j=g.val.val (.inl i) (.inl j) := rfl
theorem leviEquiv_middle (g : unitaryLevi F K hquad l v) (i j : Fin v) :
    (leviEquiv F K hquad l v g).2.val.val i j=g.val.val (.inr (.inl i)) (.inr (.inl j)) := rfl
theorem leviEquiv_last (g : unitaryLevi F K hquad l v) (i j : Fin l) :
    (pairedAuto F K hquad (Fin l) (leviEquiv F K hquad l v g).1).val i j=
      g.val.val (.inr (.inr i)) (.inr (.inr j)) := by
  exact congrArg (fun x : (Matrix (Fin l) (Fin l) K)ˣ => x.val i j)
    (factors_conditions F K hquad l v g).1.symm

end Feit.MarkedUnitaryLeviFactorsR6

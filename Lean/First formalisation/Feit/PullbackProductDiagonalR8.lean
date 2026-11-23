import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-! A product orbit with diagonal noninitial factors imposes exactly
their equalizer equations and the remaining first orbit condition.
Both directions below are actual categorical morphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.PullbackProductDiagonalR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [HasPullbacks C]
variable {A P Z T : C} (orbit : A ⟶ Z) (f : P ⟶ Z) (g h : P ⟶ T)
variable [HasEqualizer g h]

def orbitMap : A ⨯ T ⟶ Z ⨯ (T ⨯ T) :=
  prod.lift (prod.fst ≫ orbit) (prod.lift prod.snd prod.snd)

def conditionMap : P ⟶ Z ⨯ (T ⨯ T) := prod.lift f (prod.lift g h)

abbrev whole := pullback (orbitMap orbit) (conditionMap f g h)
abbrev residual := pullback orbit (equalizer.ι g h ≫ f)

theorem tail_condition :
    (pullback.snd (orbitMap orbit) (conditionMap f g h)) ≫ g=
    (pullback.snd (orbitMap orbit) (conditionMap f g h)) ≫ h := by
  have hg := congrArg (fun a=>a ≫ prod.snd ≫ prod.fst)
    (pullback.condition (f:=orbitMap orbit) (g:=conditionMap f g h))
  have hh := congrArg (fun a=>a ≫ prod.snd ≫ prod.snd)
    (pullback.condition (f:=orbitMap orbit) (g:=conditionMap f g h))
  simp only [Category.assoc,orbitMap,conditionMap,prod.lift_snd,prod.lift_fst,
    prod.lift_snd_assoc,prod.lift_fst_assoc] at hg hh
  exact hg.symm.trans hh

def toEqualizer : whole orbit f g h ⟶ equalizer g h :=
  equalizer.lift (pullback.snd _ _) (tail_condition orbit f g h)

theorem head_condition :
    (pullback.fst (orbitMap orbit) (conditionMap f g h)) ≫ prod.fst ≫ orbit=
    (pullback.snd (orbitMap orbit) (conditionMap f g h)) ≫ f := by
  have he := congrArg (fun a=>a ≫ prod.fst)
    (pullback.condition (f:=orbitMap orbit) (g:=conditionMap f g h))
  simpa only [Category.assoc,orbitMap,conditionMap,prod.lift_fst] using he

def forward : whole orbit f g h ⟶ residual orbit f g h :=
  pullback.lift (pullback.fst _ _ ≫ prod.fst) (toEqualizer orbit f g h) (by
    rw [toEqualizer,←Category.assoc,equalizer.lift_ι]
    simpa only [Category.assoc] using head_condition orbit f g h)

def backward : residual orbit f g h ⟶ whole orbit f g h :=
  pullback.lift
    (prod.lift (pullback.fst _ _) (pullback.snd _ _ ≫ equalizer.ι g h ≫ g))
    (pullback.snd _ _ ≫ equalizer.ι g h) (by
      apply prod.hom_ext
      · simp only [Category.assoc,orbitMap,conditionMap,prod.lift_fst,prod.lift_fst_assoc]
        exact pullback.condition
      · apply prod.hom_ext
        · simp only [Category.assoc,orbitMap,conditionMap,prod.lift_snd,prod.lift_fst,
            prod.lift_snd_assoc]
        · simp only [Category.assoc,orbitMap,conditionMap,prod.lift_snd,prod.lift_snd_assoc]
          rw [equalizer.condition])

def reductionIso : whole orbit f g h ≅ residual orbit f g h where
  hom := forward orbit f g h
  inv := backward orbit f g h
  hom_inv_id := by
    apply pullback.hom_ext
    · apply prod.hom_ext
      · simp only [forward,backward,Category.assoc,pullback.lift_fst_assoc,
          pullback.lift_fst,prod.lift_fst,Category.id_comp]
      · simp only [forward,backward,Category.assoc,pullback.lift_fst_assoc,
          prod.lift_snd,pullback.lift_snd_assoc,toEqualizer,equalizer.lift_ι_assoc,
          Category.id_comp]
        have he := congrArg (fun a=>a ≫ prod.snd ≫ prod.fst)
          (pullback.condition (f:=orbitMap orbit) (g:=conditionMap f g h))
        simp only [Category.assoc,orbitMap,conditionMap,prod.lift_snd,prod.lift_fst,
          prod.lift_snd_assoc,prod.lift_fst_assoc] at he
        exact he.symm
    · simp only [forward,backward,Category.assoc,pullback.lift_snd,toEqualizer,
        pullback.lift_snd_assoc,equalizer.lift_ι,Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [forward,backward,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,
        prod.lift_fst,Category.id_comp]
    · apply equalizer.hom_ext
      simp only [forward,backward,Category.assoc,pullback.lift_snd_assoc,toEqualizer,
        equalizer.lift_ι,pullback.lift_snd,Category.id_comp]

theorem reductionIso_first :
    (reductionIso orbit f g h).hom ≫ pullback.fst orbit (equalizer.ι g h ≫ f)=
      pullback.fst (orbitMap orbit) (conditionMap f g h) ≫ prod.fst :=
  pullback.lift_fst _ _ _

theorem reductionIso_coordinates :
    (reductionIso orbit f g h).hom ≫ pullback.snd orbit (equalizer.ι g h ≫ f) ≫
      equalizer.ι g h=pullback.snd (orbitMap orbit) (conditionMap f g h) := by
  simp only [reductionIso,forward,Category.assoc,pullback.lift_snd_assoc,toEqualizer,equalizer.lift_ι]

end Feit.PullbackProductDiagonalR8

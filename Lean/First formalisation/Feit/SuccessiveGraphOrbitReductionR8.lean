import Feit.PullbackProductDiagonalR8
import Feit.SuccessiveQuotientGraphsR8

/-! Eliminate the actual successive-graph orbit factors, retaining an
arbitrary first orbit condition. The forward graph and first coordinate
are inverse morphisms on the resulting pullbacks. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.SuccessiveGraphOrbitReductionR8
open SuccessiveQuotientGraphsR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [HasPullbacks C] [HasEqualizers C]
variable (r : ℕ) (X : Fin (r+1) → C)
variable (step : ∀i : Fin r,X i.castSucc ⟶ X i.succ)

theorem graphIso_inv_inclusion :
    (graphIso r X step).inv ≫ graph r X step=
      equalizer.ι (later r X) (stepped r X step) := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc,graph,Pi.lift_π]
  exact (coordinates r X step i).symm

variable {A Z : C} (orbit : A ⟶ Z) (condition : (∏ᶜ X) ⟶ Z)

def residualIso :
    pullback orbit (equalizer.ι (later r X) (stepped r X step) ≫ condition) ≅
    pullback orbit (graph r X step ≫ condition) :=
  asIso (pullback.map orbit (equalizer.ι (later r X) (stepped r X step) ≫ condition)
    orbit (graph r X step ≫ condition) (𝟙 A) (graphIso r X step).inv (𝟙 Z)
    (by simp only [Category.comp_id,Category.id_comp])
    (by rw [Category.comp_id,←Category.assoc,graphIso_inv_inclusion]))

def locusIso :
    PullbackProductDiagonalR8.whole orbit condition (later r X) (stepped r X step) ≅
      pullback orbit (graph r X step ≫ condition) :=
  PullbackProductDiagonalR8.reductionIso orbit condition (later r X) (stepped r X step) ≪≫
    residualIso r X step orbit condition

theorem locusIso_first :
    (locusIso r X step orbit condition).hom ≫
      pullback.fst orbit (graph r X step ≫ condition)=
    pullback.fst (PullbackProductDiagonalR8.orbitMap orbit)
      (PullbackProductDiagonalR8.conditionMap condition (later r X) (stepped r X step)) ≫
      prod.fst := by
  simp only [locusIso,Iso.trans_hom,Category.assoc,residualIso,asIso_hom,pullback.map,
    pullback.lift_fst,Category.comp_id]
  exact PullbackProductDiagonalR8.reductionIso_first orbit condition (later r X) (stepped r X step)

theorem locusIso_zero :
    (locusIso r X step orbit condition).hom ≫
      pullback.snd orbit (graph r X step ≫ condition)=
    pullback.snd (PullbackProductDiagonalR8.orbitMap orbit)
      (PullbackProductDiagonalR8.conditionMap condition (later r X) (stepped r X step)) ≫
      Pi.π X 0 := by
  simp only [locusIso,Iso.trans_hom,Category.assoc,residualIso,asIso_hom,pullback.map,
    pullback.lift_snd,graphIso]
  have h := congrArg (fun f=>f ≫ Pi.π X 0)
    (PullbackProductDiagonalR8.reductionIso_coordinates orbit condition (later r X) (stepped r X step))
  simpa only [Category.assoc] using h

theorem locusIso_inv_coordinates :
    (locusIso r X step orbit condition).inv ≫
      pullback.snd (PullbackProductDiagonalR8.orbitMap orbit)
        (PullbackProductDiagonalR8.conditionMap condition (later r X) (stepped r X step)) =
      pullback.snd orbit (graph r X step ≫ condition) ≫ graph r X step := by
  rw [Iso.inv_comp_eq]
  rw [←Category.assoc,locusIso_zero,Category.assoc]
  have h := PullbackProductDiagonalR8.tail_condition orbit condition (later r X) (stepped r X step)
  let e := equalizer.lift
    (pullback.snd (PullbackProductDiagonalR8.orbitMap orbit)
      (PullbackProductDiagonalR8.conditionMap condition (later r X) (stepped r X step))) h
  have he := congrArg (fun f=>e ≫ f) (graphIso_inv_inclusion r X step)
  simpa only [graphIso,Category.assoc,e,equalizer.lift_ι_assoc,equalizer.lift_ι] using he.symm

end Feit.SuccessiveGraphOrbitReductionR8

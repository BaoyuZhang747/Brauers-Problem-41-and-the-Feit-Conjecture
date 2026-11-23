import Feit.TypeAProjectiveFactorReversalR9

/-! The left-oriented PGL fixed parameter is constructed from the SAME
zeroth parameter by the literal reversed-arrow return word. All full
centralizer components are carried into the actual transported subgroup
family. Return-word and chosen-Levi recognition remain separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveLeftParameterR9
open Matrix CycleFactorReversalR9 TypeAProjectiveOppositeCycleR8
open TypeAProjectiveFactorReversalR9
variable (r : ℕ) (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

/-- The returned tuple uses only forward arrows, after factor reversal. -/
def parameter (A : Index r→MulAut (ProjGenLinGroup I L)) (s : ProjGenLinGroup I L)
    (hs : returnAction I L (rightSteps r I L (reverse r A)) (A 0) r s=s) :
    LangFixedTransporterR3.fixedSubgroup (leftAut r (ProjGenLinGroup I L) A) :=
  ⟨reverse r (forwardTuple I L (rightSteps r I L (reverse r A)) r s),by
    apply (actual_left_fixed r I L A _).mpr
    rw [reverse_reverse]
    exact (forward_fixed_iff I L _ (A 0) r s).mpr hs⟩

@[simp] theorem parameter_zero (A : Index r→MulAut (ProjGenLinGroup I L))
    (s : ProjGenLinGroup I L)
    (hs : returnAction I L (rightSteps r I L (reverse r A)) (A 0) r s=s) :
    (parameter r I L A s hs).val 0=s := by
  change forwardTuple I L (rightSteps r I L (reverse r A)) r s (rho r 0)=s
  rw [rho_zero]
  rfl

theorem parameter_coordinate (A : Index r→MulAut (ProjGenLinGroup I L))
    (s : ProjGenLinGroup I L)
    (hs : returnAction I L (rightSteps r I L (reverse r A)) (A 0) r s=s)
    (j : Index r) :
    (parameter r I L A s hs).val j=
      forwardAction I L (rightSteps r I L (reverse r A)) (rho r j).val s := rfl

/-- An actual subgroup family transported by the literal forward arrows.
It is not identified here with an independently selected Levi. -/
def transported (A : Index r→MulAut (ProjGenLinGroup I L))
    (H : Subgroup (ProjGenLinGroup I L)) : Index r→Subgroup (ProjGenLinGroup I L) :=
  fun j=>H.map (forwardAction I L (rightSteps r I L (reverse r A)) (rho r j).val).toMonoidHom

theorem parameter_full_centralizer (A : Index r→MulAut (ProjGenLinGroup I L))
    (s : ProjGenLinGroup I L)
    (hs : returnAction I L (rightSteps r I L (reverse r A)) (A 0) r s=s)
    (H : Subgroup (ProjGenLinGroup I L)) (hH : Subgroup.centralizer {s}≤H) :
    Subgroup.centralizer {(parameter r I L A s hs).val}≤
      Subgroup.pi Set.univ (transported r I L A H) := by
  intro g hg j hj
  have hc : reverse r g∈Subgroup.centralizer
      {forwardTuple I L (rightSteps r I L (reverse r A)) r s} := by
    have ht := (centralizer_iff r (ProjGenLinGroup I L)
      (parameter r I L A s hs).val g).mp hg
    change reverse r g∈Subgroup.centralizer
      {reverse r (reverse r (forwardTuple I L (rightSteps r I L (reverse r A)) r s))} at ht
    simpa only [reverse_reverse] using ht
  have hh := forward_centralizer I L (rightSteps r I L (reverse r A)) r s H hH
    hc (rho r j) (Set.mem_univ _)
  change reverse r g (rho r j)∈H.map
    (forwardAction I L (rightSteps r I L (reverse r A)) (rho r j).val).toMonoidHom at hh
  change g j∈H.map
    (forwardAction I L (rightSteps r I L (reverse r A)) (rho r j).val).toMonoidHom
  simpa only [reverse,rho_rho] using hh

end Feit.TypeAProjectiveLeftParameterR9

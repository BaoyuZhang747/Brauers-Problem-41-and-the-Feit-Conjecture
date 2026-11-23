import Feit.ConductorWidthCoprimeLin

/-! Actual projective operators are constructed from invariant irreducible
character values. This version is indexed by the original automorphism
acting group, without an auxiliary quotient or central cover. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension

variable {H A V : Type*} [Group H] [Finite H] [Group A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
  (a : A →* MulAut H)

def actionImplementers : Subgroup (A × (Module.End ℂ V)ˣ) :=
  (CyclicQuotientActionExtension.intertwiningPairs ρ.asGroupHom).comap
    (a.prodMap (MulAut.conj : (Module.End ℂ V)ˣ →* MulAut (Module.End ℂ V)ˣ))

theorem action_implementers_scalar {x : A} {s t : (Module.End ℂ V)ˣ}
    (hs : (x, s) ∈ actionImplementers ρ a) (ht : (x, t) ∈ actionImplementers ρ a) :
    ∃ c : ℂˣ, s = scalarUnit c * t := by
  have hd := (actionImplementers ρ a).mul_mem hs ((actionImplementers ρ a).inv_mem ht)
  have hc : ∀ h : H, Commute (s * t⁻¹) (ρ.asGroupHom h) := by
    intro h
    have he := hd h
    change ρ.asGroupHom (a (x * x⁻¹) h) =
      (s * t⁻¹) * ρ.asGroupHom h * (s * t⁻¹)⁻¹ at he
    simp only [mul_inv_cancel, map_one, MulAut.one_apply] at he
    have hm := congrArg (fun z => z * (s * t⁻¹)) he
    change (s * t⁻¹) * ρ.asGroupHom h = ρ.asGroupHom h * (s * t⁻¹)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
  obtain ⟨c, hc⟩ := scalar_unit_of_commutes ρ (s * t⁻¹) hc
  refine ⟨c, ?_⟩
  have he := congrArg (fun z => z * t) hc
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he

theorem exists_action_operator (x : A)
    (hinv : ∀ h : H, ρ.character (a x h) = ρ.character h) :
    ∃ t : (Module.End ℂ V)ˣ, (x, t) ∈ actionImplementers ρ a := by
  have hchar : ρ.character = Representation.character (ρ.comp (a x).toMonoidHom) := by
    funext h
    exact (hinv h).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    ρ (ρ.comp (a x).toMonoidHom) hchar
  let t := LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  refine ⟨t, ?_⟩
  intro h
  apply Units.ext
  apply LinearMap.ext
  intro v
  change ρ (a x h) v = e.toLinearEquiv (ρ h (e.toLinearEquiv.symm v))
  have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' h)
    (e.toLinearEquiv.symm v)
  change e.toLinearEquiv (ρ h (e.toLinearEquiv.symm v)) =
    ρ (a x h) (e.toLinearEquiv (e.toLinearEquiv.symm v)) at he
  rw [e.toLinearEquiv.apply_symm_apply] at he
  exact he.symm

variable (hinv : ∀ x : A, ∀ h : H, ρ.character (a x h) = ρ.character h)

def actionOperator (x : A) : (Module.End ℂ V)ˣ :=
  if x = 1 then 1 else Classical.choose (exists_action_operator ρ a x (hinv x))

@[simp] theorem actionOperator_one : actionOperator ρ a hinv 1 = 1 := by
  simp [actionOperator]

theorem actionOperator_implements (x : A) :
    (x, actionOperator ρ a hinv x) ∈ actionImplementers ρ a := by
  classical
  by_cases hx : x = 1
  · subst x
    rw [actionOperator_one]
    exact (actionImplementers ρ a).one_mem
  · rw [actionOperator, if_neg hx]
    exact Classical.choose_spec (exists_action_operator ρ a x (hinv x))

theorem exists_action_factor (x y : A) : ∃ c : ℂˣ,
    actionOperator ρ a hinv x * actionOperator ρ a hinv y =
      scalarUnit c * actionOperator ρ a hinv (x * y) := by
  have hm : (x * y, actionOperator ρ a hinv x * actionOperator ρ a hinv y) ∈
      actionImplementers ρ a :=
    (actionImplementers ρ a).mul_mem (actionOperator_implements ρ a hinv x)
      (actionOperator_implements ρ a hinv y)
  exact action_implementers_scalar ρ a (x := x * y)
    (s := actionOperator ρ a hinv x * actionOperator ρ a hinv y)
    (t := actionOperator ρ a hinv (x * y)) hm (actionOperator_implements ρ a hinv (x * y))

def actionFactor (x y : A) : ℂˣ := Classical.choose (exists_action_factor ρ a hinv x y)

theorem actionOperator_mul (x y : A) :
    actionOperator ρ a hinv x * actionOperator ρ a hinv y =
      scalarUnit (actionFactor ρ a hinv x y) * actionOperator ρ a hinv (x * y) :=
  Classical.choose_spec (exists_action_factor ρ a hinv x y)

theorem actionOperator_covariance (x : A) (h : H) :
    (actionOperator ρ a hinv x : Module.End ℂ V) * ρ h =
      ρ (a x h) * (actionOperator ρ a hinv x : Module.End ℂ V) := by
  have he := actionOperator_implements ρ a hinv x h
  change ρ.asGroupHom (a x h) =
    actionOperator ρ a hinv x * ρ.asGroupHom h * (actionOperator ρ a hinv x)⁻¹ at he
  have hm := congrArg (fun z => z * actionOperator ρ a hinv x) he
  simp only [mul_assoc, inv_mul_cancel, mul_one] at hm
  apply_fun (fun z : (Module.End ℂ V)ˣ => z.val) at hm
  exact hm.symm

end Feit.ConductorWidthWeil

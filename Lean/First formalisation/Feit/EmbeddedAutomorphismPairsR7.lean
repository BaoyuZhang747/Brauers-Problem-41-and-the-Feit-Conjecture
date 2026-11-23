import Feit.SemidirectFrobeniusRootR7

/-! Actual compatible automorphism pairs for a literal group embedding. The
finite action is retained, rather than inferred from an unproved abstract lift.
The full semidirect extension embeds in the existing algebraic Envelope. -/
noncomputable section
namespace Feit.EmbeddedAutomorphismPairsR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

def pairs : Subgroup (MulAut G × MulAut H) where
  carrier := {a | ∀x,j (a.2 x)=a.1 (j x)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    change j (a.2 (b.2 x))=a.1 (b.1 (j x))
    rw [ha,hb]
  inv_mem' := by
    intro a ha x
    change j (a.2.symm x)=a.1.symm (j x)
    apply a.1.injective
    rw [MulEquiv.apply_symm_apply,←ha,MulEquiv.apply_symm_apply]

def algebraic : pairs j→*MulAut G where
  toFun a := a.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def finiteAction : pairs j→*MulAut H where
  toFun a := a.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem square (a : pairs j) (x : H) : j (finiteAction j a x)=algebraic j a (j x) :=
  a.property x

theorem algebraic_injective (hj : Function.Injective j) : Function.Injective (algebraic j) := by
  intro a b hab
  apply Subtype.ext
  apply Prod.ext hab
  apply MulEquiv.ext
  intro x
  apply hj
  rw [a.property,b.property]
  exact congrArg (fun A : MulAut G => A (j x)) hab

abbrev Extension := SemidirectProduct G (pairs j) (algebraic j)

def forget : Extension j→*SemidirectFrobeniusRootR7.Envelope G :=
  SemidirectProduct.map (MonoidHom.id G) (algebraic j) (fun _ => rfl)

theorem forget_injective (hj : Function.Injective j) : Function.Injective (forget j) := by
  intro a b hab
  apply SemidirectProduct.ext
  · exact congrArg (fun x : SemidirectFrobeniusRootR7.Envelope G => x.left) hab
  · apply algebraic_injective j hj
    exact congrArg (fun x : SemidirectFrobeniusRootR7.Envelope G => x.right) hab

def finiteProjection : Extension j→*MulAut H :=
  (finiteAction j).comp SemidirectProduct.rightHom

theorem finiteProjection_element (y : G) (a : pairs j) :
    finiteProjection j (⟨y,a⟩ : Extension j)=finiteAction j a := rfl

theorem forget_element (y : G) (a : pairs j) :
    forget j (⟨y,a⟩ : Extension j)=SemidirectFrobeniusRootR7.element G y (algebraic j a) := rfl

end Feit.EmbeddedAutomorphismPairsR7

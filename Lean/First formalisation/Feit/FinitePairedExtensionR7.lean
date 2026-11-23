import Feit.EmbeddedAutomorphismPairsR7

/-! The actual corrected finite action of compatible preferred words.
The correcting element is retained; full Frobenius is killed only when its
finite restriction is literally the identity. -/
noncomputable section
namespace Feit.FinitePairedExtensionR7
open EmbeddedAutomorphismPairsR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

abbrev FiniteExtension := SemidirectProduct H (pairs j) (finiteAction j)

def inclusion : FiniteExtension j→*Extension j :=
  SemidirectProduct.map j (MonoidHom.id _) (fun a => by
    apply MonoidHom.ext
    intro x
    exact square j a x)

theorem inclusion_element (v : H) (a : pairs j) :
    inclusion j (⟨v,a⟩ : FiniteExtension j)=(⟨j v,a⟩ : Extension j) := rfl

theorem inclusion_injective (hj : Function.Injective j) : Function.Injective (inclusion j) := by
  intro x y he
  apply SemidirectProduct.ext
  · apply hj
    exact congrArg SemidirectProduct.left he
  · exact congrArg (fun z : Extension j => z.right) he

def action : FiniteExtension j→*MulAut H where
  toFun x := MulAut.conj x.left*finiteAction j x.right
  map_one' := by
    apply MulEquiv.ext
    intro x
    simp
  map_mul' x y := by
    apply MulEquiv.ext
    intro z
    change (x.left*finiteAction j x.right y.left)*
      finiteAction j x.right (finiteAction j y.right z)*(x.left*finiteAction j x.right y.left)⁻¹=
      x.left*finiteAction j x.right (y.left*finiteAction j y.right z*y.left⁻¹)*x.left⁻¹
    simp only [map_mul,map_inv]
    group

theorem action_element (v : H) (a : pairs j) :
    action j (⟨v,a⟩ : FiniteExtension j)=MulAut.conj v*finiteAction j a := rfl

theorem action_square (v x : H) (a : pairs j) :
    j (action j (⟨v,a⟩ : FiniteExtension j) x)=
      (MulAut.conj (j v)*algebraic j a) (j x) := by
  change j (v*finiteAction j a x*v⁻¹)=j v*algebraic j a (j x)*(j v)⁻¹
  rw [map_mul,map_mul,map_inv,square]

theorem action_inl (v : H) :
    action j (SemidirectProduct.inl v)=MulAut.conj v := by
  change MulAut.conj v*finiteAction j 1=MulAut.conj v
  rw [map_one,mul_one]

theorem action_frobenius (r : pairs j) (hr : finiteAction j r=1) :
    action j (⟨1,r⟩ : FiniteExtension j)=1 := by
  rw [action_element,hr,mul_one]
  exact map_one MulAut.conj

theorem action_fieldProjection {Q : Type*} [Group Q] (pi : MulAut H→*Q)
    (hinner : ∀v : H,pi (MulAut.conj v)=1) (x : FiniteExtension j) :
    pi (action j x)=pi (finiteAction j x.right) := by
  change pi (MulAut.conj x.left*finiteAction j x.right)=_
  rw [map_mul,hinner,one_mul]

end Feit.FinitePairedExtensionR7

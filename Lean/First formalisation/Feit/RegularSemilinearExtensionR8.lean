import Feit.EmbeddedAutomorphismPairsR7

/-! A genuine regular semidirect extension. The regular group is injected,
and the action kernel is retained as an embedded subgroup rather than removed
by passing to an automorphism image. -/
noncomputable section
namespace Feit.RegularSemilinearExtensionR8
variable {G N Q : Type*} [Group G] [Group N] [Group Q]
  (j : N→*G) (c : G→*MulAut N) (A : Q→*MulAut G) (B : Q→*MulAut N)

abbrev Extension := SemidirectProduct G Q A

def regular : G→*Extension A := SemidirectProduct.inl

def special : N→*Extension A := (regular A).comp j

theorem regular_injective : Function.Injective (regular A) :=
  SemidirectProduct.inl_injective

theorem special_injective (hj : Function.Injective j) : Function.Injective (special j A) :=
  (regular_injective A).comp hj

variable (hj : Function.Injective j)
  (hc : ∀g n,j (c g n)=g*j n*g⁻¹)
  (hAB : ∀q n,j (B q n)=A q (j n))

include hj hc hAB in
theorem equivariance (q : Q) (g : G) : c (A q g)=B q*c g*(B q)⁻¹ := by
  apply MulEquiv.ext
  intro n
  apply hj
  change j (c (A q g) n)=j (B q (c g ((B q).symm n)))
  rw [hc,hAB,hc,map_mul,map_mul,map_inv,←hAB,MulEquiv.apply_symm_apply]

def action : Extension A→*MulAut N :=
  SemidirectProduct.lift c B (fun q => by
    apply MonoidHom.ext
    intro g
    exact equivariance j c A B hj hc hAB q g)

theorem action_element (g : G) (q : Q) :
    action j c A B hj hc hAB (⟨g,q⟩ : Extension A)=c g*B q := rfl

theorem action_regular (g : G) : action j c A B hj hc hAB (regular A g)=c g := by
  change c g*B 1=c g
  rw [map_one,mul_one]

theorem action_special (n : N) : action j c A B hj hc hAB (special j A n)=MulAut.conj n := by
  rw [special,MonoidHom.comp_apply,action_regular]
  apply MulEquiv.ext
  intro m
  apply hj
  rw [hc]
  change j n*j m*(j n)⁻¹=j (n*m*n⁻¹)
  simp only [map_mul,map_inv]

theorem action_square (x : Extension A) (n : N) :
    j (action j c A B hj hc hAB x n)=x.left*A x.right (j n)*x.left⁻¹ := by
  change j (c x.left (B x.right n))=_
  rw [hc,hAB]

theorem special_conjugation (x : Extension A) (n : N) :
    special j A (action j c A B hj hc hAB x n)=x*special j A n*x⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply SemidirectProduct.ext
  · change j (action j c A B hj hc hAB x n)*A 1 x.left=x.left*A x.right (j n)
    rw [map_one,MulAut.one_apply,action_square]
    group
  · change 1*x.right=x.right*1
    simp only [one_mul,mul_one]

instance finite [Finite G] [Finite Q] : Finite (Extension A) :=
  Finite.of_equiv (G×Q) SemidirectProduct.equivProd.symm

theorem action_kernel {O : Type*} [Group O] (pi : MulAut N→*O)
    (hc0 : ∀g,pi (c g)=1) (hfaith : Function.Injective (pi.comp B)) :
    (action j c A B hj hc hAB).ker=c.ker.map (regular A) := by
  ext x
  constructor
  · intro hx
    have hproj : pi (B x.right)=1 := by
      have he := congrArg pi hx
      change pi (c x.left*B x.right)=pi 1 at he
      simpa only [map_mul,hc0,one_mul,map_one] using he
    have hq : x.right=1 := hfaith (by simpa only [MonoidHom.comp_apply,map_one] using hproj)
    have hcX : c x.left=1 := by
      change c x.left*B x.right=1 at hx
      simpa only [hq,map_one,mul_one] using hx
    refine ⟨x.left,hcX,?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hq.symm
  · rintro ⟨g,hg,rfl⟩
    change action j c A B hj hc hAB (regular A g)=1
    rw [action_regular]
    exact hg

theorem action_surjective {O : Type*} [Group O] (pi : MulAut N→*O)
    (hker : pi.ker=c.range) (hsurj : Function.Surjective (pi.comp B)) :
    Function.Surjective (action j c A B hj hc hAB) := by
  intro x
  obtain ⟨q,hq⟩ := hsurj (pi x)
  have hm : x*(B q)⁻¹∈c.range := by
    rw [←hker]
    change pi (x*(B q)⁻¹)=1
    rw [map_mul,map_inv,show pi (B q)=pi x from hq,mul_inv_cancel]
  obtain ⟨g,hg⟩ := hm
  refine ⟨⟨g,q⟩,?_⟩
  rw [action_element,hg]
  group

end Feit.RegularSemilinearExtensionR8

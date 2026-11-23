import Feit.E7MixedUpperProjectiveR49

/-! Literal coordinate square for the mixed lower subgroup. The original
field projection and quotient agree on c,u,delta,h. Their equality on all
of H follows from the already constructed monomial coordinates. This is
the exact link identifying the two returns from the SAME X. -/
noncomputable section
namespace Feit.E7MixedOriginalQuotientSquareR49
open E7MixedQuotientCocycleR48 E7MixedUpperProjectiveR49

def fieldCoordinate {E : Type*} [Group E] (f : ℕ) [NeZero f]
    (g : E) (hg : g^f=1) : Cf f→*E where
  toFun x := g^x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change g^((x.toAdd+y.toAdd).val)=g^x.toAdd.val*g^y.toAdd.val
    rw [ZMod.val_add,←pow_eq_pow_mod _ hg,pow_add]

theorem fieldCoordinate_generator {E : Type*} [Group E]
    (f : ℕ) [NeZero f] (g : E) (hg : g^f=1) :
    fieldCoordinate f g hg (fieldGenerator f)=g := by
  change g^((1 : ZMod f).val)=g
  rw [←Nat.cast_one,ZMod.val_natCast,←pow_eq_pow_mod _ hg,pow_one]

theorem original_quotient_square
    {H E : Type*} [Group H] [Group E] (f : ℕ) [NeZero f]
    (c u d h : H) (field : H→*Cf f) (quotient : H→*E)
    (g : E) (hg : g^f=1)
    (hfc : field c=1) (hfu : field u=1) (hfd : field d=1)
    (hfh : field h=fieldGenerator f)
    (hqc : quotient c=1) (hqu : quotient u=1) (hqd : quotient d=1)
    (hqh : quotient h=g)
    (hwords : ∀ x : H, ∃ r t v k : ℕ, x=(c^r*u^t*d^v)*h^k) :
    ∀ x : H, quotient x=g^(field x).toAdd.val := by
  let q := (fieldCoordinate f g hg).comp field
  have hc : q c=1 := by simp only [q,MonoidHom.comp_apply,hfc,map_one]
  have hu : q u=1 := by simp only [q,MonoidHom.comp_apply,hfu,map_one]
  have hd : q d=1 := by simp only [q,MonoidHom.comp_apply,hfd,map_one]
  have hh : q h=g := by
    change fieldCoordinate f g hg (field h)=g
    rw [hfh,fieldCoordinate_generator]
  intro x
  change quotient x=q x
  obtain ⟨r,t,v,k,rfl⟩ := hwords x
  simp only [map_mul,map_pow,hqc,hqu,hqd,hqh,hc,hu,hd,hh,one_pow,one_mul]

#check fieldCoordinate
#check fieldCoordinate_generator
#check original_quotient_square
end Feit.E7MixedOriginalQuotientSquareR49

import Feit.SourceFiniteFieldConventionR5

/-! A character on an actual group annihilated by a positive prime-to-p
exponent lifts through the SAME global source convention, with exact values. -/
noncomputable section
namespace Feit.BoundedCharacterSourceLiftR9
variable (G : Type*) [Group G] (L : Type*) [Field L] (p : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : ℕ) (hpos : 0<h) (hcop : h.Coprime p) (hann : ∀x:G,x^h=1)
  (chi : G→*ℂˣ)

def rootHom : G→*PrimeToRootConventionR4.primeToRoots p ℂˣ where
  toFun x := ⟨chi x,⟨h,hpos,hcop,by rw [←map_pow,hann,map_one]⟩⟩
  map_one' := Subtype.ext chi.map_one
  map_mul' x y := Subtype.ext (chi.map_mul x y)

def lift : G→*Lˣ :=
  psi.symm.toMonoidHom.comp (rootHom G p h hpos hcop hann chi)

theorem psi_lift (x : G) :
    (psi (lift G L p psi h hpos hcop hann chi x)).val=chi x :=
  congrArg Subtype.val (psi.apply_symm_apply (rootHom G p h hpos hcop hann chi x))

end Feit.BoundedCharacterSourceLiftR9

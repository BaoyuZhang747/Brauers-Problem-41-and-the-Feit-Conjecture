import Feit.RegularCharacterSeriesSupplementR7

/-! An arbitrary regular-group correction can be replaced by an actual
Levi correction after a proved N*L factorization. The outer automorphism
and diagonal factor need not separately fix the character. -/
noncomputable section
namespace Feit.RegularCharacterCompensationR8
variable (N G : Type) [Group N] [Group G]
  (j : N→*G) (hj : Function.Injective j) (a : G→*MulAut N)
  (hsquare : ∀(g : G)(x : N),j (a g x)=g*j x*g⁻¹)

include hj hsquare in
theorem product_word_character (n : N) (g : G) (A : MulAut N) (chi : Irr N) :
    Irr.automorphism (a (j n*g)*A) chi=Irr.automorphism (a g*A) chi := by
  rw [map_mul,mul_assoc,Irr.automorphism_mul,
    RegularCharacterSeriesSupplementR7.inner_character N G j hj a hsquare]

include hj hsquare in
theorem exists_left_correction (L : Subgroup G)
    (hcover : ∀g : G,∃(n : N)(l : L),j n*l.val=g)
    (g : G) (A : MulAut N) (chi : Irr N)
    (hfix : Irr.automorphism (a g*A) chi=chi) :
    ∃(n : N)(l : L),g=j n*l.val ∧ Irr.automorphism (a l.val*A) chi=chi := by
  obtain ⟨n,l,hg⟩ := hcover g
  refine ⟨n,l,hg.symm,?_⟩
  rw [←hg,product_word_character N G j hj a hsquare] at hfix
  exact hfix
end Feit.RegularCharacterCompensationR8

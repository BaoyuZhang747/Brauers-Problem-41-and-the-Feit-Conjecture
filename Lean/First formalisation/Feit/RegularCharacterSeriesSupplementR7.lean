import Feit.OrdinaryCharacterAction

/-! For an actual regular-group conjugation action, a proved N*L cover
extends L-stability of a character series to the whole regular group.
No separate N-stability premise: inner automorphisms fix actual characters. -/

noncomputable section
namespace Feit.RegularCharacterSeriesSupplementR7
variable (N G : Type) [Group N] [Group G]
  (j : N →* G) (hj : Function.Injective j) (a : G →* MulAut N)
  (hsquare : ∀(g : G)(x : N),j (a g x)=g*j x*g⁻¹)

include hj hsquare in
theorem inner_value (n x : N) : a (j n) x=n*x*n⁻¹ := by
  apply hj
  rw [hsquare,map_mul,map_mul,map_inv]

include hj hsquare in
theorem inner_character (n : N) (chi : Irr N) : Irr.automorphism (a (j n)) chi=chi := by
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro x
  rw [inner_value N G j hj a hsquare]
  exact Irr.apply_conj chi x n

include hj hsquare in
theorem product_character (n : N) (g : G) (chi : Irr N) :
    Irr.automorphism (a (j n*g)) chi=Irr.automorphism (a g) chi := by
  rw [map_mul,Irr.automorphism_mul,inner_character N G j hj a hsquare]

include hj hsquare in
theorem series_preserved (L : Subgroup G)
    (hcover : ∀g : G,∃(n : N)(l : L),j n*l.val=g)
    (E : Set (Irr N))
    (hL : ∀(l : L)(chi : Irr N),chi∈E ↔Irr.automorphism (a l.val) chi∈E)
    (g : G) (chi : Irr N) : chi∈E ↔Irr.automorphism (a g) chi∈E := by
  obtain ⟨n,l,rfl⟩ := hcover g
  rw [product_character N G j hj a hsquare]
  exact hL l chi

end Feit.RegularCharacterSeriesSupplementR7

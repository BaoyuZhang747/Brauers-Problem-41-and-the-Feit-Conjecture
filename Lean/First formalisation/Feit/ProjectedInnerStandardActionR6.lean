import Feit.OrdinaryCharacterAction
import Feit.PCoreQuotientAutomorphismsR6

/-! Actual projection squares determine the quotient action. A parabolic
inner factor descends to the corresponding Levi inner factor, which acts
trivially on every actual irreducible character. -/

noncomputable section
namespace Feit.ProjectedInnerStandardActionR6

variable {P L : Type} [Group P] [Group L]
  (f : P →* L) (hf : Function.Surjective f)
  (a b : MulAut P) (aL bL : MulAut L)
  (ha : ∀ x, f (a x)=aL (f x))
  (hb : ∀ x, f (b x)=bL (f x))

include hf ha hb in
theorem quotient_factor (g : P) (hfactor : a=MulAut.conj g*b) :
    aL=MulAut.conj (f g)*bL := by
  ext y
  obtain ⟨x,rfl⟩ := hf y
  rw [← ha]
  rw [hfactor]
  change f (g*b x*g⁻¹)=f g*bL (f x)*(f g)⁻¹
  rw [map_mul,map_mul,map_inv,hb]

include hf ha hb in
theorem character_action (g : P) (hfactor : a=MulAut.conj g*b) (psi : Irr L) :
    Irr.automorphism aL psi=Irr.automorphism bL psi := by
  rw [quotient_factor f hf a b aL bL ha hb g hfactor,Irr.automorphism_mul]
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro x
  exact (Irr.automorphism bL psi).apply_conj x (f g)

theorem pCore_descended_character (p : ℕ) (hker : NormalPCoreR6.pCore p P=f.ker)
    (g : P) (hfactor : a=MulAut.conj g*b) (psi : Irr L) :
    Irr.automorphism (PCoreQuotientAutomorphismsR6.descendedAut p f hf hker a) psi=
      Irr.automorphism (PCoreQuotientAutomorphismsR6.descendedAut p f hf hker b) psi :=
  character_action f hf a b _ _
    (fun x => (PCoreQuotientAutomorphismsR6.descendedAut_projection p f hf hker a x).symm)
    (fun x => (PCoreQuotientAutomorphismsR6.descendedAut_projection p f hf hker b x).symm)
    g hfactor psi

end Feit.ProjectedInnerStandardActionR6

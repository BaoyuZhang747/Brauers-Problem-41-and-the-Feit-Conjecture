import Feit.G2PrincipalScalarCharactersR26

/-! Every rational algebra character of the same canonical G2 Hecke algebra
is one of the four literal scalar characters. This does not classify higher
dimensional simple modules or attach original principal-series labels. -/
noncomputable section
namespace Feit.G2PrincipalScalarClassificationR26
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26
open Feit.G2PrincipalScalarCharactersR26

theorem generator_value (q : ℚ) (f : Hecke q →ₐ[ℚ] ℚ) (i : Fin 2) :
    f (gen q i) = q ∨ f (gen q i) = -1 := by
  have h := congrArg f
    (CoxeterHeckePresentationR2.quadratic ℚ CoxeterMatrix.G₂ (fun _ => q) i)
  have hm : (f (gen q i) - q) * (f (gen q i) + 1) = 0 := by
    simpa using h
  rcases mul_eq_zero.mp hm with hq | hn
  · exact Or.inl (sub_eq_zero.mp hq)
  · exact Or.inr (by linarith)

theorem exists_sign_pair (q : ℚ) (f : Hecke q →ₐ[ℚ] ℚ) :
    ∃ p : Bool × Bool, character q p.1 p.2 = f := by
  obtain ⟨a, ha⟩ : ∃ a : Bool, f (gen q 0) = signValue q a := by
    rcases generator_value q f 0 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, f (gen q 1) = signValue q b := by
    rcases generator_value q f 1 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨(a, b), ?_⟩
  apply CoxeterHeckePresentationR2.hom_ext ℚ CoxeterMatrix.G₂ (fun _ => q)
  intro i
  fin_cases i
  · exact (character_zero q a b).trans ha.symm
  · exact (character_one q a b).trans hb.symm

theorem exists_unique_sign_pair (q : ℚ) (hq : 1 < q) (f : Hecke q →ₐ[ℚ] ℚ) :
    ∃! p : Bool × Bool, character q p.1 p.2 = f := by
  obtain ⟨p, hp⟩ := exists_sign_pair q f
  refine ⟨p, hp, ?_⟩
  intro r hr
  exact character_injective q hq (hr.trans hp.symm)

end Feit.G2PrincipalScalarClassificationR26

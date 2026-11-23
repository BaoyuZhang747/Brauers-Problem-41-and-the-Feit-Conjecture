import Feit.ModularInvariantProjectiveOperators

/-! The quotient factor set over an algebraically closed field is derived from actual module invariance.
This adapts the generic Schur/transversal argument of InvariantProjectiveFactor.
No modular trace equality or projective multiplication law is assumed. -/

set_option maxHeartbeats 800000
noncomputable section
namespace Feit.ModularInvariantProjective
open ModularCyclicExtension

variable {K A V : Type*} [Field K] [IsAlgClosed K] [Group A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
variable (N : Subgroup A) [N.Normal]
  (ρ : Representation K N V) [Representation.IsIrreducible ρ]
variable (hinv : ∀ a : A, Nonempty (Representation.Equiv ρ
  (ρ.comp (conjugationAction N a).toMonoidHom)))

theorem implementers_scalar {a : A} {s t : (Module.End K V)ˣ}
    (hs : (a, s) ∈ implementers N ρ) (ht : (a, t) ∈ implementers N ρ) :
    ∃ c : Kˣ, s = scalarUnit c * t := by
  have hd := (implementers N ρ).mul_mem hs ((implementers N ρ).inv_mem ht)
  have hc : ∀ n : N, Commute (s * t⁻¹) (ρ.asGroupHom n) := by
    intro n
    have he := hd n
    change ρ.asGroupHom (conjugationAction N (a * a⁻¹) n) =
      (s * t⁻¹) * ρ.asGroupHom n * (s * t⁻¹)⁻¹ at he
    simp only [mul_inv_cancel, map_one, MulAut.one_apply] at he
    have hm := congrArg (fun z => z * (s * t⁻¹)) he
    change (s * t⁻¹) * ρ.asGroupHom n = ρ.asGroupHom n * (s * t⁻¹)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
  obtain ⟨c, hc⟩ := scalar_unit_of_commutes ρ (s * t⁻¹) hc
  refine ⟨c, ?_⟩
  have h := congrArg (fun z => z * t) hc
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

theorem exists_factor (q r : A ⧸ N) : ∃ c : Kˣ,
    projective N ρ hinv (representative N q) * projective N ρ hinv (representative N r) =
      scalarUnit c * projective N ρ hinv (representative N q * representative N r) := by
  have hq := projective_implements N ρ hinv (representative N q)
  have hr := projective_implements N ρ hinv (representative N r)
  have hm : ((representative N q, projective N ρ hinv (representative N q)) *
      (representative N r, projective N ρ hinv (representative N r))) ∈ implementers N ρ :=
    (implementers N ρ).mul_mem hq hr
  exact implementers_scalar N ρ (a := representative N q * representative N r)
    (s := projective N ρ hinv (representative N q) * projective N ρ hinv (representative N r))
    (t := projective N ρ hinv (representative N q * representative N r))
    hm (projective_implements N ρ hinv _)

/-- The scalar is chosen from Schur's lemma, indexed by genuine quotient cosets. -/
def factor (q r : A ⧸ N) : Kˣ := (exists_factor N ρ hinv q r).choose

theorem factor_representatives (q r : A ⧸ N) :
    projective N ρ hinv (representative N q) * projective N ρ hinv (representative N r) =
      scalarUnit (factor N ρ hinv q r) *
        projective N ρ hinv (representative N q * representative N r) :=
  (exists_factor N ρ hinv q r).choose_spec

omit [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
  [Representation.IsIrreducible ρ] in
theorem factor_normal_multiples (a b : A) (n m : N) (c : Kˣ)
    (h : projective N ρ hinv a * projective N ρ hinv b =
      scalarUnit c * projective N ρ hinv (a * b)) :
    projective N ρ hinv (n.val * a) * projective N ρ hinv (m.val * b) =
      scalarUnit c * projective N ρ hinv ((n.val * a) * (m.val * b)) := by
  have hab : (n.val * a) * (m.val * b) =
      ((n * conjugationAction N a m : N) : A) * (a * b) := by
    simp [conjugationAction_apply_coe, mul_assoc]
  rw [hab, projective_normal_mul, projective_normal_mul, projective_normal_mul, map_mul]
  calc
    _ = (ρ.asGroupHom n * ρ.asGroupHom (conjugationAction N a m)) *
        (projective N ρ hinv a * projective N ρ hinv b) := by
      simp only [mul_assoc]
      rw [← mul_assoc (projective N ρ hinv a), projective_intertwines N ρ hinv a m]
      simp only [mul_assoc]
    _ = _ := by
      rw [h]
      have hc := scalarUnit_commute c
        (ρ.asGroupHom n * ρ.asGroupHom (conjugationAction N a m))
      rw [← mul_assoc, ← hc.eq, mul_assoc]

/-- Literal projective multiplication, with factor inflated from A/N. -/
theorem projective_mul (a b : A) :
    projective N ρ hinv a * projective N ρ hinv b =
      scalarUnit (factor N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) *
        projective N ρ hinv (a * b) := by
  have h := factor_normal_multiples N ρ hinv
    (representative N (QuotientGroup.mk' N a)) (representative N (QuotientGroup.mk' N b))
    (normalPart N a) (normalPart N b) _
    (factor_representatives N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))
  simpa only [normalPart_factor] using h

end Feit.ModularInvariantProjective

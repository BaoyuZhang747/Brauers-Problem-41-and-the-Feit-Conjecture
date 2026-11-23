import Feit.SourceMixedGraphComparisonR36

/-! The selected lower character is invariant under the literal intersection
action. All action squares are native coordinates; the selected-series
stabilizer equivalence supplies the character equality on the SAME beta. -/
noncomputable section
namespace Feit.SelectedGraphLowerInvariantR36

/-- Transport selected-series stabilizer equality through the original lower square. -/
theorem selected_lower_invariant
    {N A : Type} [Group N] [Group A]
    (j : N →* A) [j.range.Normal] (phi : A →* MulAut N)
    (hc : ∀ a n, j (phi a n) = a * j n * a⁻¹)
    (M : Subgroup N) (B0 B : Subgroup A) (hBB0 : B ≤ B0)
    (lact : B0 →* MulAut M)
    (hval : ∀ v : B0, ∀ u : M, (lact v u).val = phi v.val u.val)
    (lower : M ≃* (j.range ⊓ B : Subgroup A))
    (hsquare : ∀ u : M, (lower u).val = j u.val)
    (chi : Irr N) (beta : Irr M)
    (hselect : ∀ v : B0,
      Irr.automorphism (phi v.val) chi = chi ↔
        Irr.automorphism (lact v) beta = beta)
    (hupper : ∀ v : B, Irr.automorphism (phi v.val) chi = chi) :
    ∀ v : B, ∀ u : M,
      beta (lower.symm
        (CoprimeMultiplicitySourceGeometryR2.intersectionAction j.range B v (lower u))) =
          beta u := by
  intro v u
  let v0 : B0 := ⟨v.val, hBB0 v.property⟩
  have hcoord : lower (lact v0 u) =
      CoprimeMultiplicitySourceGeometryR2.intersectionAction j.range B v (lower u) := by
    apply Subtype.ext
    rw [hsquare, hval, hc,
      CoprimeMultiplicitySourceGeometryR2.intersectionAction_coe, hsquare]
  have hfix : Irr.automorphism (lact v0) beta = beta :=
    (hselect v0).mp (hupper v)
  rw [← hcoord, lower.symm_apply_apply]
  exact (Irr.automorphism_eq_self_iff _ _).mp hfix u

end Feit.SelectedGraphLowerInvariantR36

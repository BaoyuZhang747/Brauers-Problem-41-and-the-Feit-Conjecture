import Feit.EvenDTrialityToralOriginalLiftsR44
import Mathlib.Algebra.Group.Action.Prod

/-! The original A1 version of O13. The parameter alone is not regular:
its Weyl stabilizer is the two-element W(A1). Pair it with the SAME chosen
positive A1 root. The nonidentity reflection moves this root, so the pair
has trivial Weyl stabilizer. Applying the already checked correction
uniqueness to this pair derives the literal cube, commutation and power
relations for the original positive-system-preserving corrections.

The source interface is W_s=W_I for the actual connected A1 centralizer,
the rank-one Weyl group {1,s_delta}, and its reflection on the chosen root.
These are precise root/centralizer background inputs. None of the desired
O13 relations or regularity of the A1 parameter is assumed. The original
parameter/root normalization and actual pinned lift remain separate.
-/

set_option Elab.async false
namespace Feit.EvenDTrialityA1OriginalLiftsR45

variable {E Q P R : Type} [Group E] [Group Q] [MulAction E P] [MulAction E R]
  (pi : E →* Q) (t : P) (delta : R) (F : P → P)
  (hF : Function.Injective F)
  (hcov : ∀ (g : E) (x : P), F (g • x)=g • F x)
  (reflection : E)
  (hW : ∀ g, pi g=1 → g • t=t → g=1 ∨ g=reflection)
  (hreflection : reflection • delta ≠ delta)

private def pairField (z : P × R) : P × R := (F z.1,z.2)

private theorem pairField_iterate (n : ℕ) (z : P × R) :
    (pairField F)^[n] z=(F^[n] z.1,z.2) := by
  induction n with
  | zero => rfl
  | succ n hn =>
      rw [Function.iterate_succ_apply',hn,Function.iterate_succ_apply']
      rfl

include hF hcov hW hreflection in
/-- The SAME A1 parameter and positive root give the original relations.
The same two-element Weyl stabilizer is used throughout. -/
theorem original_relations (gamma v w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgammaRoot : gamma • delta=delta)
    (hgraph : (pi gamma)^3=1) (hvW : pi v=1) (hwW : pi w=1)
    (hv : v • F t=t) (hvRoot : v • delta=delta)
    (hw : w • F^[r] t=t) (hwRoot : w • delta=delta) :
    gamma^3=1 ∧ gamma*v=v*gamma ∧ v^r=w := by
  have hf : Function.Injective (pairField F : P × R → P × R) := by
    intro x y h
    apply Prod.ext
    · apply hF
      simpa only [pairField] using congrArg (fun z : P × R => z.1) h
    · simpa only [pairField] using congrArg (fun z : P × R => z.2) h
  have hc (g : E) (z : P × R) : pairField F (g • z)=g • pairField F z := by
    apply Prod.ext
    · exact hcov g z.1
    · rfl
  have hr (g : E) (hg : pi g=1) (hz : g • (t,delta)=(t,delta)) : g=1 := by
    have ht : g • t=t := congrArg Prod.fst hz
    have hd : g • delta=delta := congrArg Prod.snd hz
    rcases hW g hg ht with h | h
    · exact h
    · exact False.elim (hreflection (h ▸ hd))
  apply EvenDTrialityToralOriginalLiftsR44.original_relations
    pi (t,delta) (pairField F) hf hc hr gamma v w r
  · exact Prod.ext hgamma hgammaRoot
  · exact hgraph
  · exact hvW
  · exact hwW
  · exact Prod.ext hv hvRoot
  · rw [pairField_iterate]
    exact Prod.ext hw hwRoot

end Feit.EvenDTrialityA1OriginalLiftsR45

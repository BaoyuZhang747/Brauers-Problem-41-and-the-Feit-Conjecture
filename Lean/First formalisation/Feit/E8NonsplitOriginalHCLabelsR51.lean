import Feit.E8NonsplitOriginalCensusR51
import Feit.E8NonsplitOriginalLeviFieldR51

/-! The independently chosen HC-compatible ambient Jordan bijection is
used only to identify its four endpoint labels. Injectivity and absence
of cuspidality are derived from that bijection and the universal cusp
criterion. No equality with the canonical ambient map is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalHCLabelsR51
open E8NonsplitOriginalCensusR51 E8NonsplitOriginalLeviFieldR51

variable {G I : Type} [Group G]
  (series : Set (Irr G)) (compatible : (I × Fin 3) ≃ series) (bad : Bool → I)

def originalHC (p : Bool × Bool) : Irr G :=
  (compatible (bad p.1, endpoint p.2)).val

theorem original_hc_in_series (p : Bool × Bool) :
    originalHC series compatible bad p ∈ series :=
  (compatible (bad p.1, endpoint p.2)).property

theorem original_hc_injective (hbad : Function.Injective bad) :
    Function.Injective (originalHC series compatible bad) := by
  intro p q h
  have he : (bad p.1, endpoint p.2) = (bad q.1, endpoint q.2) :=
    compatible.injective (Subtype.ext h)
  exact Prod.ext (hbad (congrArg (fun x : I × Fin 3 => x.1) he))
    (endpoint_injective (congrArg (fun x : I × Fin 3 => x.2) he))

theorem original_hc_noncuspidal (cuspidal : Irr G → Prop) (cuspidalE6 : I → Prop)
    (hcusp : ∀ i j, cuspidal (compatible (i,j)).val ↔ cuspidalE6 i ∧ j = 1)
    (p : Bool × Bool) : ¬ cuspidal (originalHC series compatible bad p) := by
  intro h
  exact endpoint_ne_one p.2 ((hcusp (bad p.1) (endpoint p.2)).mp h).2

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]

theorem original_inflated_conjugate (theta : Bool → Irr L)
    (hconj : ∀ i l, star (theta i l) = theta (!i) l) (i : Bool) (p : P) :
    star (inflated P L U hLP hUP hdis hfactor (theta i) p) =
      inflated P L U hLP hUP hdis hfactor (theta (!i)) p := by
  rw [original_inflated_values, original_inflated_values, hconj]

end Feit.E8NonsplitOriginalHCLabelsR51

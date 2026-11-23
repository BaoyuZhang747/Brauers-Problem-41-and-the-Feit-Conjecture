import Feit.ParabolicInflationCovarianceR13
import Feit.OrdinarySurjectiveInflationR6

/-! The SAME canonical Levi characters in the nonsplit E6*A2 argument.
The GM 4.7.6 proof retains the DM Levi family and adjusts the ambient
HC-compatible map. Ordinary field covariance and the separately cited
unipotent field fixation derive lower-character invariance. Actual Levi
projection then constructs the inflated irreducible character and proves
its field and positive-field invariance. No equality of ambient Jordan
maps or invariance of the desired lower character is a source premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalLeviFieldR51
open ParabolicLeviProjectionR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

variable {G C I : Type} [Group G] [Group C]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]

theorem original_projection_surjective :
    Function.Surjective (projection P L U hLP hUP hdis hfactor) := by
  intro l
  exact ⟨Subgroup.inclusion hLP l, projection_levi P L U hLP hUP hdis hfactor l⟩

def inflated (theta : Irr L) : Irr P :=
  OrdinarySurjectiveInflationR6.inflate (projection P L U hLP hUP hdis hfactor)
    (original_projection_surjective P L U hLP hUP hdis hfactor) theta

theorem original_inflated_values (theta : Irr L) (p : P) :
    inflated P L U hLP hUP hdis hfactor theta p =
      theta (projection P L U hLP hUP hdis hfactor p) :=
  OrdinarySurjectiveInflationR6.inflate_apply _ _ theta p

theorem original_inflated_field (theta : Irr L) :
    (inflated P L U hLP hUP hdis hfactor theta).field = theta.field :=
  OrdinarySurjectiveInflationR6.inflate_field _ _ theta

variable (phi : MulAut G) (hP : P.map phi.toMonoidHom = P)
  (hL : L.map phi.toMonoidHom = L) (hU : U.map phi.toMonoidHom = U)
  (canonical : I → Irr L) (unipotent : I → Irr C)
  (hUnipotent : Function.Injective unipotent) (fieldLabel : Equiv.Perm I)
  (fieldC : MulAut C)
  (htransport : ∀ i x, unipotent (fieldLabel i) x = unipotent i (fieldC x))
  (hfixed : ∀ i x, unipotent i (fieldC x) = unipotent i x)
  (hcanonical : ∀ i l, canonical i l =
    canonical (fieldLabel i) ((subgroupEquiv phi L L hL).symm l))

include hUnipotent htransport hfixed in
theorem original_field_label (i : I) : fieldLabel i = i := by
  apply hUnipotent
  apply Irr.ext
  intro x
  exact (htransport i x).trans (hfixed i x)

include hUnipotent htransport hfixed hcanonical in
theorem original_levi_field_fixed (i : I) (l : L) :
    canonical i (subgroupEquiv phi L L hL l) = canonical i l := by
  rw [hcanonical, MulEquiv.symm_apply_apply,
    original_field_label unipotent hUnipotent fieldLabel fieldC htransport hfixed i]

include hUnipotent htransport hfixed hcanonical hP hU in
theorem original_inflated_field_fixed (i : I) (p : P) :
    inflated P L U hLP hUP hdis hfactor (canonical i)
      (subgroupEquiv phi P P hP p) =
    inflated P L U hLP hUP hdis hfactor (canonical i) p := by
  have hPm : ∀ x ∈ P, phi x ∈ P := by
    intro x hx
    rw [← hP]
    exact ⟨x, hx, rfl⟩
  have hLm : ∀ x ∈ L, phi x ∈ L := by
    intro x hx
    rw [← hL]
    exact ⟨x, hx, rfl⟩
  have hUm : ∀ x ∈ U, phi x ∈ U := by
    intro x hx
    rw [← hU]
    exact ⟨x, hx, rfl⟩
  have hproj := projection_natural P L U hLP hUP hdis hfactor
    P L U hLP hUP hdis hfactor phi.toMonoidHom hPm hLm hUm p
  change projection P L U hLP hUP hdis hfactor (subgroupEquiv phi P P hP p) =
    subgroupEquiv phi L L hL (projection P L U hLP hUP hdis hfactor p) at hproj
  rw [original_inflated_values, original_inflated_values, hproj]
  exact original_levi_field_fixed L phi hL canonical unipotent hUnipotent
    fieldLabel fieldC htransport hfixed hcanonical i _

end Feit.E8NonsplitOriginalLeviFieldR51

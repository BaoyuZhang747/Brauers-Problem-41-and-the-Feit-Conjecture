import Feit.RadicalSemilinearReturnR13
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The actual radical sum between equivariant-function models of induction.
Its target equivariance follows from the common Levi action and the original
radical decomposition; right-translation equivariance is then literal. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedRadicalFieldR13
open RadicalSemilinearReturnR13

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

theorem sum_radical_invariant (W : Subgroup G) (f : G → V) (w0 : W) (x : G) :
    radical (K := K) W f ((w0 : G) * x) = radical (K := K) W f x := by
  classical
  change (∑ w : W, f ((w : G)⁻¹ * ((w0 : G) * x))) =
    ∑ w : W, f ((w : G)⁻¹ * x)
  calc
    _ = ∑ w : W, f (((w0 * w : W) : G)⁻¹ * ((w0 : G) * x)) :=
      (Equiv.sum_comp (Equiv.mulLeft w0)
        (fun w : W => f ((w : G)⁻¹ * ((w0 : G) * x)))).symm
    _ = _ := by simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]

theorem sum_levi_equivariant (P L W : Subgroup G) (hLP : L ≤ P)
    (hnorm : L ≤ Subgroup.normalizer (W : Set G)) (ρ : Representation K P V)
    (f : Representation.coindV P.subtype ρ) (l : L) (x : G) :
    radical (K := K) W f.val ((l : G) * x) =
      ρ (Subgroup.inclusion hLP l) (radical (K := K) W f.val x) := by
  classical
  let e : W ≃ W := (W.normalizerMonoidHom ⟨(l : G), hnorm l.property⟩).toEquiv
  have he (w : W) : (e w : G) = (l : G) * (w : G) * (l : G)⁻¹ := rfl
  change (∑ w : W, f.val ((w : G)⁻¹ * ((l : G) * x))) =
    ρ (Subgroup.inclusion hLP l) (∑ w : W, f.val ((w : G)⁻¹ * x))
  calc
    _ = ∑ w : W, f.val ((e w : G)⁻¹ * ((l : G) * x)) :=
      (Equiv.sum_comp e (fun w : W => f.val ((w : G)⁻¹ * ((l : G) * x)))).symm
    _ = ∑ w : W, ρ (Subgroup.inclusion hLP l) (f.val ((w : G)⁻¹ * x)) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [he]
      have hx := f.property (Subgroup.inclusion hLP l) ((w : G)⁻¹ * x)
      simpa only [Subgroup.subtype_apply, Subgroup.coe_inclusion, mul_inv_rev,
        inv_inv, mul_assoc, inv_mul_cancel_left] using hx
    _ = _ := (map_sum _ _ _).symm

theorem sum_mem_coind (P Q L W : Subgroup G)
    (ρP : Representation K P V) (ρQ : Representation K Q V)
    (hLP : L ≤ P) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
    (hnorm : L ≤ Subgroup.normalizer (W : Set G))
    (hfactor : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
    (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
      ρQ (Subgroup.inclusion hLQ l))
    (hkernel : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
    (f : Representation.coindV P.subtype ρP) :
    radical (K := K) W f.val ∈ Representation.coindV Q.subtype ρQ := by
  intro q x
  obtain ⟨l, w, hq⟩ := hfactor q
  have hq' : q = Subgroup.inclusion hLQ l * Subgroup.inclusion hWQ w :=
    Subtype.ext hq
  change radical (K := K) W f.val ((q : G) * x) = ρQ q (radical (K := K) W f.val x)
  rw [hq, mul_assoc, sum_levi_equivariant P L W hLP hnorm ρP f,
    sum_radical_invariant, hcommon, hq', map_mul, hkernel, mul_one]

/-- The unnormalised radical-sum intertwiner, with no supplied intertwining law. -/
def transfer (P Q L W : Subgroup G)
    (ρP : Representation K P V) (ρQ : Representation K Q V)
    (hLP : L ≤ P) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
    (hnorm : L ≤ Subgroup.normalizer (W : Set G))
    (hfactor : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
    (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
      ρQ (Subgroup.inclusion hLQ l))
    (hkernel : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1) :
    (Representation.coind P.subtype ρP).IntertwiningMap
      (Representation.coind Q.subtype ρQ) where
  toLinearMap := ((radical (K := K) W).comp (Representation.coindV P.subtype ρP).subtype).codRestrict
    _ (sum_mem_coind P Q L W ρP ρQ hLP hLQ hWQ hnorm hfactor hcommon hkernel)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (∑ w : W, f.val (((w : G)⁻¹ * x) * g)) =
      ∑ w : W, f.val ((w : G)⁻¹ * (x * g))
    simp only [mul_assoc]

theorem transfer_apply (P Q L W : Subgroup G)
    (ρP : Representation K P V) (ρQ : Representation K Q V)
    (hLP : L ≤ P) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
    (hnorm : L ≤ Subgroup.normalizer (W : Set G))
    (hfactor : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
    (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
      ρQ (Subgroup.inclusion hLQ l))
    (hkernel : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
    (f : Representation.coindV P.subtype ρP) (x : G) :
    (transfer P Q L W ρP ρQ hLP hLQ hWQ hnorm hfactor hcommon hkernel f).val x =
      ∑ w : W, f.val ((w : G)⁻¹ * x) := rfl

end Feit.CoinducedRadicalFieldR13

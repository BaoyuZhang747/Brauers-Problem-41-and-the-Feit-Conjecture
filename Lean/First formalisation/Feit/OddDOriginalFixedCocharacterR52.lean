import Feit.ImportedFiniteHyperplaneR52
import Mathlib.Algebra.CharZero.Infinite

/-! Original graph12 central cocharacter on the SAME rational root space.
The torus-centralizer dictionary supplies the root restrictions on the
already constructed central subspace. Mathlib's finite hyperplane avoidance
selects one vector there. The full-rank actual cocharacter lattice realizes
a positive scalar multiple, preserving its zero roots and every graph/inner
actor that fixes the subspace pointwise. The precise dual root-space
identification and actual lattice realization remain explicit inputs.
No characteristic-two eigenvalue argument or new background theory is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalFixedCocharacterR52

theorem exists_original_fixed_regular_cocharacter
    {V L A R : Type*} [AddCommGroup V] [Module ℚ V] [Finite R]
    (centralSpace : Submodule ℚ V) (root : R → Module.Dual ℚ V)
    (leviRoots : Set R)
    (hvanish : ∀ r∈leviRoots, ∀ v∈centralSpace, root r v=0)
    (houtside : ∀ r, r∉leviRoots → ∃ v∈centralSpace, root r v≠0)
    (hproper : ∃ r, r∉leviRoots)
    (realize : L → V)
    (hrealize : ∀ v : V, ∃ d : ℚ, 0<d ∧ ∃ mu : L, realize mu=d • v)
    (actor : A → V →ₗ[ℚ] V)
    (hfixed : ∀ a v, v∈centralSpace → actor a v=v) :
    ∃ (mu : L) (v : V) (d : ℚ), v∈centralSpace ∧ 0<d ∧
      realize mu=d • v ∧ realize mu≠0 ∧
      (∀ r, root r (realize mu)=0 ↔ r∈leviRoots) ∧
      ∀ a, actor a (realize mu)=realize mu := by
  obtain ⟨v,hv,houtsidev⟩ :=
    Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_mem_ne_zero_of_forall_exists centralSpace
      (fun r : {r : R // r∉leviRoots} => root r.val)
      (fun r => houtside r.val r.property)
  obtain ⟨d,hd,mu,hmu⟩ := hrealize v
  have hroots (r : R) : root r (realize mu)=0 ↔ r∈leviRoots := by
    rw [hmu,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right (ne_of_gt hd)]
    constructor
    · intro hz
      by_contra hr
      exact houtsidev ⟨r,hr⟩ hz
    · intro hr
      exact hvanish r hr v hv
  refine ⟨mu,v,d,hv,hd,hmu,?_,hroots,?_⟩
  · intro hz
    obtain ⟨r,hr⟩ := hproper
    apply hr
    apply (hroots r).mp
    rw [hz,map_zero]
  · intro a
    rw [hmu,map_smul,hfixed a v hv]

#check exists_original_fixed_regular_cocharacter
end Feit.OddDOriginalFixedCocharacterR52

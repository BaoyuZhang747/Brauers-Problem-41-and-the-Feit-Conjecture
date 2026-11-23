import Feit.EvenDOriginalOneSpaceNondegenerateR49

/-! The literal rational 1-eigenspace of the original parameter supplies
the odd symmetry. Its nondegeneracy is now derived by averaging over the
same cyclic parameter action. Only ambient nondegeneracy, the raw cyclic
action and the usual quadratic/Dickson dictionaries remain inputs.
Rational nontriviality/base extension and geometric graph identification
remain separate original-source obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalAveragedSymmetryR49
open EvenDOriginalOneSpaceNondegenerateR49 EvenDOriginalGraphSymmetryR49

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

def oneSpace (s : V ≃ₗ[K] V) : Submodule K V :=
  LinearMap.ker (s.toLinearMap-LinearMap.id)

theorem mem_oneSpace (s : V ≃ₗ[K] V) (v : V) : v∈oneSpace s ↔ s v=v := by
  change s v-v=0 ↔ s v=v
  exact sub_eq_zero

theorem original_one_space_cyclic_fixed
    {H : Type*} [Group H] (rho : H →* (V ≃ₗ[K] V))
    (s : V ≃ₗ[K] V) (generator : H) (hgenerator : rho generator=s)
    (hpowers : ∀ h : H, ∃ k : ℕ, rho h=s^k) (v : V) :
    v∈oneSpace s ↔ ∀ h : H, rho h v=v := by
  rw [mem_oneSpace]
  constructor
  · intro hv h
    obtain ⟨k,hk⟩ := hpowers h
    rw [hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change (s^k) (s v)=v
      rw [hv,ih]
  · intro hv
    simpa only [hgenerator] using hv generator

theorem original_averaged_rational_odd_symmetry
    {H : Type*} [Group H] [Fintype H]
    (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K) (hQ0 : Q 0=0)
    (hpolar : ∀ x y, Q (x+y)=Q x+Q y+B x y)
    (halternating : ∀ v, B v v=0)
    (hquadratic : ∀ (v x : V) (c : K),
      Q (x+c • v)=Q x+c^2*Q v+c*B x v)
    (rho : H →* (V ≃ₗ[K] V)) (horder : (Fintype.card H : K)≠0)
    (hpreserve : ∀ h x y, B (rho h x) (rho h y)=B x y)
    (hambient : ∀ v : V, v≠0 → ∃ x : V, B x v≠0)
    (s : V ≃ₗ[K] V) (generator : H) (hgenerator : rho generator=s)
    (hpowers : ∀ h : H, ∃ k : ℕ, rho h=s^k)
    [Nontrivial (oneSpace s)]
    (dickson : (V ≃ₗ[K] V) → ZMod 2)
    (hrank : ∀ g, (∀ x, Q (g x)=Q x) → dickson g=
      (Module.finrank K (LinearMap.range (g.toLinearMap-LinearMap.id)) : ZMod 2)) :
    ∃ v : oneSpace s, Q v≠0 ∧ ∃ j : V ≃ₗ[K] V,
      (∀ x, j x=x+(B x v / Q v) • (v : V)) ∧
      Function.Involutive j ∧ (∀ x, Q (j x)=Q x) ∧
      (∀ x, j (s x)=s (j x)) ∧
      Module.finrank K (LinearMap.range (j.toLinearMap-LinearMap.id))=1 ∧
      dickson j=1 := by
  have hW := original_one_space_cyclic_fixed rho s generator hgenerator hpowers
  have hnondeg := original_fixed_one_space_nondegenerate B rho horder
    hpreserve hambient (oneSpace s) hW
  have hs (v : oneSpace s) : s v=v := (mem_oneSpace s v).mp v.property
  have hsPolar (x y : V) : B (s x) (s y)=B x y := by
    simpa only [hgenerator] using hpreserve generator x y
  exact original_rational_odd_symmetry B Q hQ0 hpolar halternating hquadratic
    (oneSpace s) hnondeg s hs hsPolar dickson hrank

#check oneSpace
#check mem_oneSpace
#check original_one_space_cyclic_fixed
#check original_averaged_rational_odd_symmetry
end Feit.EvenDOriginalAveragedSymmetryR49

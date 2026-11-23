import Feit.B3CliffordFactorKernelR44
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The other original Clifford step in b3_small_rank.tex lines46--50.
Moving ordered monomials in disjoint orthogonal summands past one another
has the published sign (-1)^(|s||t|). Even supports make that sign one.
Bilinearity gives commutation of the actual even Clifford factor images,
and their product homomorphism is constructed, not supplied. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3CliffordFactorCommutationR44

variable {k C I : Type*} [Field k] [Ring C] [Algebra k C] [Fintype I]
  (b : Module.Basis (Finset I) k C) (W V : Finset I) (hWV : Disjoint W V)
  (hmonomial : ∀ s t : Finset I, Disjoint s t →
    b s * b t = (-1 : C) ^ (s.card * t.card) * (b t * b s))

include hWV hmonomial in
theorem even_supported_commute (x y : C)
    (hx : ∀ s, b.repr x s ≠ 0 → s ⊆ W ∧ Even s.card)
    (hy : ∀ t, b.repr y t ≠ 0 → t ⊆ V ∧ Even t.card) : Commute x y := by
  classical
  rw [← b.sum_repr x, ← b.sum_repr y]
  apply Commute.sum_left
  intro s _
  apply Commute.sum_right
  intro t _
  by_cases hs : b.repr x s = 0
  · simp [hs]
  by_cases ht : b.repr y t = 0
  · simp [ht]
  obtain ⟨hsW, hsEven⟩ := hx s hs
  obtain ⟨htV, _⟩ := hy t ht
  have hst : Disjoint s t := Finset.disjoint_left.mpr (fun i hi hj =>
    Finset.disjoint_left.mp hWV (hsW hi) (htV hj))
  have he : Even (s.card * t.card) := hsEven.mul_right t.card
  have hc : Commute (b s) (b t) := by
    have hm := hmonomial s t hst
    rw [he.neg_one_pow, one_mul] at hm
    exact hm
  exact (hc.smul_left (b.repr x s)).smul_right (b.repr y t)

variable {G H N : Type*} [Group G] [Group H] [Group N]
  (left : G →* N) (right : H →* N)
  (clifford : N →* Cˣ) (hclifford : Function.Injective clifford)
  (hleft : ∀ g s, b.repr (clifford (left g) : C) s ≠ 0 → s ⊆ W ∧ Even s.card)
  (hright : ∀ h t, b.repr (clifford (right h) : C) t ≠ 0 → t ⊆ V ∧ Even t.card)

include hWV hmonomial hclifford hleft hright in
theorem factor_commute (g : G) (h : H) : Commute (left g) (right h) := by
  apply hclifford
  apply Units.ext
  simpa only [map_mul, Units.val_mul] using
    (even_supported_commute b W V hWV hmonomial
      (clifford (left g) : C) (clifford (right h) : C) (hleft g) (hright h)).eq

def productMap : G × H →* N where
  toFun x := left x.1 * right x.2
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one, mul_one]
  map_mul' x y := by
    have hc := factor_commute b W V hWV hmonomial left right clifford
      hclifford hleft hright y.1 x.2
    simpa only [Prod.fst_mul, Prod.snd_mul, map_mul] using
      hc.mul_mul_mul_comm (left x.1) (right y.2)

@[simp] theorem productMap_left (g : G) :
    productMap b W V hWV hmonomial left right clifford hclifford hleft hright (g, 1) = left g := by
  simp [productMap]

@[simp] theorem productMap_right (h : H) :
    productMap b W V hWV hmonomial left right clifford hclifford hleft hright (1, h) = right h := by
  simp [productMap]

end Feit.B3CliffordFactorCommutationR44

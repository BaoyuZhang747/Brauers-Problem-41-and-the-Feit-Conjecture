import Feit.CarterGammaCorootGeometryR17

/-! A finite rational linear action has a symmetric positive invariant form.
The construction uses a finite basis and sums coordinate products over the
actual group. It does not require a faithful action. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteActionPositiveFormR17

variable {H V ι : Type*} [Group H] [Fintype H] [Fintype ι]
  [AddCommGroup V] [Module ℚ V]
  (A : H →* V ≃ₗ[ℚ] V) (b : Module.Basis ι ℚ V)

def value (x y : V) : ℚ :=
  ∑ g : H, ∑ i : ι, b.repr (A g x) i * b.repr (A g y) i

theorem value_add_left (x y z : V) :
    value A b (x + y) z = value A b x z + value A b y z := by
  simp [value, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

theorem value_add_right (x y z : V) :
    value A b x (y + z) = value A b x y + value A b x z := by
  simp [value, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

theorem value_smul_left (c : ℚ) (x y : V) :
    value A b (c • x) y = c • value A b x y := by
  simp [value, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem value_smul_right (c : ℚ) (x y : V) :
    value A b x (c • y) = c • value A b x y := by
  simp [value, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm, mul_assoc]

def form : V →ₗ[ℚ] V →ₗ[ℚ] ℚ where
  toFun x :=
    { toFun := value A b x
      map_add' := value_add_right A b x
      map_smul' := fun c y => value_smul_right A b c x y }
  map_add' x y := LinearMap.ext (value_add_left A b x y)
  map_smul' c x := LinearMap.ext (value_smul_left A b c x)

theorem symmetric (x y : V) : form A b x y = form A b y x := by
  change value A b x y = value A b y x
  simp only [value, mul_comm]

theorem positive (x : V) (hx : x ≠ 0) : 0 < form A b x x := by
  change 0 < ∑ g : H, ∑ i : ι, b.repr (A g x) i * b.repr (A g x) i
  apply Finset.sum_pos' (fun g _ => Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
  refine ⟨1, Finset.mem_univ _, ?_⟩
  simp only [map_one, LinearEquiv.coe_one, id_eq]
  have hex : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hh
    apply hx
    apply b.repr.injective
    ext i
    simpa using hh i
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, by simpa only [pow_two] using sq_pos_of_ne_zero hi⟩

theorem invariant (h : H) (x y : V) :
    form A b (A h x) (A h y) = form A b x y := by
  change (∑ g : H, ∑ i : ι, b.repr (A g (A h x)) i * b.repr (A g (A h y)) i) =
    ∑ g : H, ∑ i : ι, b.repr (A g x) i * b.repr (A g y) i
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro g
  simp only [Equiv.coe_mulRight, map_mul, LinearEquiv.mul_apply]

end Feit.FiniteActionPositiveFormR17

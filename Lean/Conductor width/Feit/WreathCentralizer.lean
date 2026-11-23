import Feit.WreathProduct

/-!
# The actual centralizer of a nontrivial wreath base subgroup

Single-coordinate elements force the permutation of a centralizing element
to act trivially. Under a faithful permutation action, the whole centralizer
is exactly the embedded power of the original centralizer. No centralizer
equality is an input.
-/

namespace Feit.PermutationWreathProduct

universe u v w
variable {H : Type u} {A : Type v} {Ω : Type w} [Group H] [Group A]
  {rho : A →* Equiv.Perm Ω}

/-- The actual image of the full power of a subgroup in the normal base. -/
def baseSubgroup (N : Subgroup H) : Subgroup (PermutationWreathProduct H rho) :=
  (Subgroup.pi Set.univ (fun _ : Ω => N)).map baseEmbedding

@[simp] theorem mem_baseSubgroup_iff (N : Subgroup H)
    (x : PermutationWreathProduct H rho) :
    x ∈ baseSubgroup N ↔ x.right = 1 ∧ ∀ i, x.left i ∈ N := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨rfl, fun i => hf i (Set.mem_univ i)⟩
  · rintro ⟨hr, hl⟩
    refine ⟨x.left, fun i _ => hl i, ?_⟩
    ext i <;> simp [hr]

@[simp] theorem baseEmbedding_mem_baseSubgroup (N : Subgroup H) (f : Ω → H) :
    baseEmbedding (rho := rho) f ∈ baseSubgroup N ↔ ∀ i, f i ∈ N := by
  simp

/-- Commutation with an arbitrary literal base element, at one coordinate. -/
theorem centralizer_base_coordinate {N : Subgroup H}
    {x : PermutationWreathProduct H rho}
    (hx : x ∈ Subgroup.centralizer (baseSubgroup (rho := rho) N : Set (PermutationWreathProduct H rho)))
    (f : Ω → H) (hf : ∀ i, f i ∈ N) (i : Ω) :
    f (rho x.right i) * x.left i = x.left i * f i := by
  have h := Subgroup.mem_centralizer_iff.mp hx
    (baseEmbedding f) ((baseEmbedding_mem_baseSubgroup N f).mpr hf)
  have hi := congrArg (fun z : PermutationWreathProduct H rho => z.left i) h
  simpa using hi

/-- A nontrivial coefficient at a single position detects every moved point. -/
theorem centralizer_base_permutation_eq_one {N : Subgroup H} (hN : N ≠ ⊥)
    {x : PermutationWreathProduct H rho}
    (hx : x ∈ Subgroup.centralizer (baseSubgroup (rho := rho) N : Set (PermutationWreathProduct H rho))) :
    rho x.right = 1 := by
  classical
  let : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  obtain ⟨n, hnN, hn⟩ := N.exists_ne_one_of_nontrivial
  ext i
  change rho x.right i = i
  by_contra hi
  let f : Ω → H := fun j => if j = i then n else 1
  have hf : ∀ j, f j ∈ N := by
    intro j
    dsimp [f]
    split_ifs
    · exact hnN
    · exact N.one_mem
  have he := centralizer_base_coordinate hx f hf i
  have hn1 : x.left i * n = x.left i * 1 := by
    simpa [f, hi] using he.symm
  exact hn (mul_left_cancel hn1)

/-- Each base coordinate of a centralizing element lies in the actual
centralizer of the coefficient subgroup. No faithfulness is needed here. -/
theorem centralizer_base_coordinates {N : Subgroup H}
    {x : PermutationWreathProduct H rho}
    (hx : x ∈ Subgroup.centralizer (baseSubgroup (rho := rho) N : Set (PermutationWreathProduct H rho))) (i : Ω) :
    x.left i ∈ Subgroup.centralizer (N : Set H) := by
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  exact centralizer_base_coordinate hx (fun _ => n) (fun _ => hn) i

/-- The full centralizer without a faithfulness hypothesis: its permutation
acts trivially and all base entries centralize the original subgroup. -/
theorem mem_centralizer_baseSubgroup_iff (N : Subgroup H) (hN : N ≠ ⊥)
    (x : PermutationWreathProduct H rho) :
    x ∈ Subgroup.centralizer (baseSubgroup (rho := rho) N : Set (PermutationWreathProduct H rho)) ↔
      rho x.right = 1 ∧ ∀ i, x.left i ∈ Subgroup.centralizer (N : Set H) := by
  constructor
  · intro hx
    exact ⟨centralizer_base_permutation_eq_one hN hx, centralizer_base_coordinates hx⟩
  · rintro ⟨hp, hc⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨hyr, hyl⟩ := (mem_baseSubgroup_iff N y).mp hy
    ext i
    · simpa [hyr, hp] using Subgroup.mem_centralizer_iff.mp (hc i) (y.left i) (hyl i)
    · simp [hyr]

/-- Under a faithful action, centralizing the nontrivial base forces a
trivial permutation coordinate. -/
theorem centralizer_base_right_eq_one (N : Subgroup H) (hN : N ≠ ⊥)
    (hrho : Function.Injective rho) {x : PermutationWreathProduct H rho}
    (hx : x ∈ Subgroup.centralizer (baseSubgroup (rho := rho) N : Set (PermutationWreathProduct H rho))) : x.right = 1 := by
  apply hrho
  simpa using centralizer_base_permutation_eq_one hN hx

/-- The actual subgroup equality used before the central quotient in the
component construction: `C_(H wr A)(N^Ω) = C_H(N)^Ω`. -/
theorem centralizer_baseSubgroup (N : Subgroup H) (hN : N ≠ ⊥)
    (hrho : Function.Injective rho) :
    Subgroup.centralizer (baseSubgroup (rho := rho) N : Set (PermutationWreathProduct H rho)) =
      baseSubgroup (Subgroup.centralizer (N : Set H)) := by
  ext x
  rw [mem_centralizer_baseSubgroup_iff N hN, mem_baseSubgroup_iff]
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨hrho (by simpa using hp), hc⟩
  · rintro ⟨hr, hc⟩
    exact ⟨by simp [hr], hc⟩

end Feit.PermutationWreathProduct

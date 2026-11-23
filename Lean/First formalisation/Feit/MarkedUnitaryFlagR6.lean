import Feit.MarkedUnitaryLeviFactorsR6

/-! The literal marked hyperbolic unitary parabolic is the stabilizer of
the first isotropic space. Its orthogonal complement is exactly the first
plus middle coordinate space, including when the middle space is empty. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryFlagR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 QuadraticFiniteFieldTraceOneR2
open MatrixPermutationConjugationR3 FiniteUnitaryFixedMatricesR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem first_mem_iff (x : Index l v → K) : x∈firstSpace K l v ↔
    (∀ i, x (.inr (.inl i))=0) ∧ (∀ i, x (.inr (.inr i))=0) := by
  constructor
  · intro hx
    exact ⟨fun i => hx _ (by simp),fun i => hx _ (by simp)⟩
  · rintro ⟨hm,hl⟩ i hi
    rcases i with i | (i | i)
    · simp at hi
    · exact hm i
    · exact hl i

theorem firstMiddle_mem_iff (x : Index l v → K) : x∈firstMiddleSpace K l v ↔
    ∀ i, x (.inr (.inr i))=0 := by
  constructor
  · intro hx i
    exact hx _ (by simp)
  · intro hx i hi
    rcases i with i | (i | i)
    · simp at hi
    · simp at hi
    · exact hx i

theorem form_mulVec (x : Index l v → K) (i : Index l v) :
    ((formUnit K l v).val *ᵥ x) i=x ((reversal l v) i) := by
  simp [Matrix.mulVec,dotProduct,formUnit,permutationUnit_apply,reversal]

def pairing (x y : Index l v → K) : K :=
  (sigma F K hquad ∘ x) ⬝ᵥ ((formUnit K l v).val *ᵥ y)

theorem pairing_first_single (i : Fin l) (y : Index l v → K) :
    pairing F K hquad l v (Pi.single (.inl i) 1) y=y (.inr (.inr i)) := by
  have hs : sigma F K hquad ∘ Pi.single (Sum.inl i : Index l v) (1:K)=Pi.single (.inl i) 1 := by
    funext j
    simp [Pi.single_apply,-sigma_apply]
  rw [pairing,hs,single_dotProduct,one_mul,form_mulVec]
  rfl

theorem orthogonal_first_iff (y : Index l v → K) :
    (∀ x∈firstSpace K l v, pairing F K hquad l v x y=0) ↔ y∈firstMiddleSpace K l v := by
  rw [firstMiddle_mem_iff]
  constructor
  · intro h i
    have hh := h (Pi.single (.inl i) 1) (single_mem_coordinateSpace K (block l v) (.inl i))
    simpa only [pairing_first_single] using hh
  · intro hy x hx
    obtain ⟨hm,hl⟩ := (first_mem_iff K l v x).mp hx
    unfold pairing dotProduct
    apply Finset.sum_eq_zero
    intro i hi
    rw [form_mulVec]
    rcases i with i | (i | i)
    · simp [reversal,hy i]
    · simp [hm i,-sigma_apply]
    · simp [hl i,-sigma_apply]

theorem first_isotropic (x y : Index l v → K)
    (hx : x∈firstSpace K l v) (hy : y∈firstSpace K l v) :
    pairing F K hquad l v x y=0 :=
  (orthogonal_first_iff F K hquad l v y).mpr
    (firstSpace_le_firstMiddleSpace K l v hy) x hx

theorem pairing_action (g : hyperbolicGU F K hquad l v) (x y : Index l v → K) :
    pairing F K hquad l v (g.val.val *ᵥ x) (g.val.val *ᵥ y)=pairing F K hquad l v x y := by
  have hm : sigma F K hquad ∘ (g.val.val *ᵥ x)=g.val.val.map (sigma F K hquad) *ᵥ (sigma F K hquad ∘ x) := by
    funext i
    exact (sigma F K hquad).toRingHom.map_mulVec g.val.val x i
  have hg := (mem_unitaryGroup (sigma F K hquad).toRingEquiv (formUnit K l v) g.val).mp g.property
  change (g.val.val.map (sigma F K hquad)).transpose * (formUnit K l v).val *
    g.val.val=(formUnit K l v).val at hg
  unfold pairing
  rw [hm]
  calc
    (g.val.val.map (sigma F K hquad) *ᵥ (sigma F K hquad ∘ x)) ⬝ᵥ
        ((formUnit K l v).val *ᵥ (g.val.val *ᵥ y))=
      (sigma F K hquad ∘ x) ⬝ᵥ (g.val.val.map (sigma F K hquad)).transpose *ᵥ
        ((formUnit K l v).val *ᵥ (g.val.val *ᵥ y)) := by
          rw [dotProduct_transpose_mulVec,dotProduct_comm]
    _ = (sigma F K hquad ∘ x) ⬝ᵥ (((g.val.val.map (sigma F K hquad)).transpose *
        (formUnit K l v).val * g.val.val) *ᵥ y) := by rw [mulVec_mulVec,mulVec_mulVec]
    _ = _ := by rw [hg]

include hquad in
theorem inverse_preserves (S : Submodule K (Index l v → K)) (g : ambient K l v)
    (hg : ∀ x∈S, g.val *ᵥ x∈S) : ∀ x∈S, g.inv *ᵥ x∈S := by
  let : Finite K := finite_extension F K hquad
  let f : S→S := fun x => ⟨g.val *ᵥ x.val,hg x.val x.property⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact (Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit) (congrArg Subtype.val he)
  intro x hx
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hf ⟨x,hx⟩
  have hy' : g.val *ᵥ y.val=x := congrArg Subtype.val hy
  rw [← hy',mulVec_mulVec,g.inv_val,one_mulVec]
  exact y.property

theorem preserves_orthogonal (g : hyperbolicGU F K hquad l v)
    (hg : ∀ x∈firstSpace K l v, g.val.val *ᵥ x∈firstSpace K l v) :
    ∀ y∈firstMiddleSpace K l v, g.val.val *ᵥ y∈firstMiddleSpace K l v := by
  intro y hy
  apply (orthogonal_first_iff F K hquad l v _).mp
  intro x hx
  have hi := inverse_preserves F K hquad l v (firstSpace K l v) g.val hg x hx
  have he := pairing_action F K hquad l v g (g.val.inv *ᵥ x) y
  rw [mulVec_mulVec,g.val.val_inv,one_mulVec] at he
  exact he.trans ((orthogonal_first_iff F K hquad l v y).mpr hy _ hi)

def parabolic : Subgroup (ambient K l v) :=
  MarkedLinearParabolicGeometryR6.parabolic K l v ⊓ hyperbolicGU F K hquad l v

theorem mem_parabolic_iff (g : hyperbolicGU F K hquad l v) :
    g.val∈parabolic F K hquad l v ↔
      ∀ x∈firstSpace K l v, g.val.val *ᵥ x∈firstSpace K l v := by
  constructor
  · intro hg
    exact ((mem_parabolic_iff_flag K l v g.val).mp hg.1).1
  · intro hg
    exact ⟨(mem_parabolic_iff_flag K l v g.val).mpr
      ⟨hg,preserves_orthogonal F K hquad l v g hg⟩,g.property⟩

theorem diagonalLevi_le_parabolic : unitaryLevi F K hquad l v ≤ parabolic F K hquad l v :=
  fun _ hg => ⟨levi_le_parabolic K l v hg.1,hg.2⟩

end Feit.MarkedUnitaryFlagR6

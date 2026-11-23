import Feit.ConjugationImageTransport
import Feit.PerfectCentralDefect
import Mathlib.GroupTheory.SemidirectProduct

/-! Actual semidirect-product geometry for the selector construction.
The ambient group is N ⋊ I. Its action is Int(n)a, and the lower group is
the literal inverse image of I0 under that action. The product hypothesis
I=Inn(N)I0 derives the required supplement; no supplement is assumed. -/

noncomputable section
namespace Feit.SelectorAutomorphismGeometryR2

variable {N : Type*} [Group N] (I : Subgroup (MulAut N))

abbrev Ambient := N ⋊[I.subtype] I

instance [Finite N] : Finite (Ambient I) :=
  Finite.of_equiv (N × I) SemidirectProduct.equivProd.symm

def normal : Subgroup (Ambient I) :=
  (SemidirectProduct.rightHom : Ambient I →* I).ker

instance : (normal I).Normal := MonoidHom.normal_ker _

def normalEquiv : N ≃* normal I where
  toFun n := ⟨SemidirectProduct.inl n, by simp [normal]⟩
  invFun x := x.val.left
  left_inv n := rfl
  right_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact x.property.symm
  map_mul' x y := Subtype.ext (map_mul SemidirectProduct.inl x y)

@[simp] theorem normalEquiv_val (n : N) :
    (normalEquiv I n : Ambient I) = SemidirectProduct.inl n := rfl

theorem normal_eq_range : normal I = (SemidirectProduct.inl : N →* Ambient I).range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

instance [Group.IsPerfect N] : Group.IsPerfect (normal I) :=
  Group.IsPerfect.ofSurjective (f := (normalEquiv I).toMonoidHom) (normalEquiv I).surjective

def action : Ambient I →* MulAut N :=
  (MulAut.congr (normalEquiv I).symm).toMonoidHom.comp (conjugationAction (normal I))

@[simp] theorem action_apply (x : Ambient I) (n : N) :
    action I x n = x.left * (x.right.val n) * x.left⁻¹ := by
  change (x * SemidirectProduct.inl n * x⁻¹).left = _
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]

theorem action_eq (x : Ambient I) :
    action I x = MulAut.conj x.left * x.right.val := by
  apply MulEquiv.ext
  exact action_apply I x

@[simp] theorem action_inl (n : N) :
    action I (SemidirectProduct.inl n) = MulAut.conj n := by
  apply MulEquiv.ext
  intro m
  rw [action_apply]
  rfl

@[simp] theorem action_inr (a : I) :
    action I (SemidirectProduct.inr a) = a.val := by
  apply MulEquiv.ext
  intro n
  rw [action_apply]
  change 1 * a.val n * (1 : N)⁻¹ = a.val n
  simp only [inv_one, one_mul, mul_one]

theorem action_range (hinner : (MulAut.conj : N →* MulAut N).range ≤ I) :
    (action I).range = I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [action_eq]
    exact I.mul_mem (hinner ⟨x.left, rfl⟩) x.right.property
  · intro a ha
    exact ⟨SemidirectProduct.inr ⟨a, ha⟩, action_inr I ⟨a, ha⟩⟩

theorem action_ker : (action I).ker = Subgroup.centralizer (normal I : Set (Ambient I)) := by
  rw [← conjugationAction_ker]
  ext x
  change MulAut.congr (normalEquiv I).symm (conjugationAction (normal I) x) = 1 ↔
    conjugationAction (normal I) x = 1
  exact (MulAut.congr (normalEquiv I).symm).map_eq_one_iff

def lower (I0 : Subgroup (MulAut N)) : Subgroup (Ambient I) := I0.comap (action I)

/-- The original subgroup of N selected by its inner action. -/
def originalLower (I0 : Subgroup (MulAut N)) : Subgroup N :=
  I0.comap (MulAut.conj : N →* MulAut N)

@[simp] theorem inl_mem_lower (I0 : Subgroup (MulAut N)) (n : N) :
    SemidirectProduct.inl n ∈ lower I I0 ↔ n ∈ originalLower I0 := by
  change action I (SemidirectProduct.inl n) ∈ I0 ↔ _
  rw [action_inl]
  rfl

theorem centralizer_le_lower (I0 : Subgroup (MulAut N)) :
    Subgroup.centralizer (normal I : Set (Ambient I)) ≤ lower I I0 := by
  rw [← action_ker]
  intro x hx
  change action I x ∈ I0
  rw [show action I x = 1 from hx]
  exact I0.one_mem

/-- The source product condition, stated with actual inner automorphisms. -/
def InnerProduct (I0 : Subgroup (MulAut N)) : Prop :=
  ∀ a : I, ∃ n : N, ∃ b : I0, a.val = MulAut.conj n * b.val

theorem normal_sup_lower (I0 : Subgroup (MulAut N))
    (hinner : (MulAut.conj : N →* MulAut N).range ≤ I)
    (hproduct : InnerProduct I I0) : normal I ⊔ lower I I0 = ⊤ := by
  apply top_unique
  intro x _
  have hx : action I x ∈ I := by
    exact (action_range I hinner).le ⟨x, rfl⟩
  obtain ⟨n, b, hb⟩ := hproduct ⟨action I x, hx⟩
  change action I x = MulAut.conj n * b.val at hb
  let y : Ambient I := (SemidirectProduct.inl n)⁻¹ * x
  have hy : y ∈ lower I I0 := by
    change action I ((SemidirectProduct.inl n)⁻¹ * x) ∈ I0
    rw [map_mul, map_inv, action_inl, hb, inv_mul_cancel_left]
    exact b.property
  have hn : SemidirectProduct.inl n ∈ normal I := (normalEquiv I n).property
  have h := Subgroup.mul_mem_sup hn hy
  simpa only [y, mul_inv_cancel_left] using h

theorem normal_inf_lower (I0 : Subgroup (MulAut N)) :
    normal I ⊓ lower I I0 =
      (originalLower I0).map (SemidirectProduct.inl : N →* Ambient I) := by
  ext x
  constructor
  · rintro ⟨hn, hx⟩
    rw [normal_eq_range] at hn
    obtain ⟨n, rfl⟩ := hn
    exact ⟨n, (inl_mem_lower I I0 n).mp hx, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(normalEquiv I n).property, (inl_mem_lower I I0 n).mpr hn⟩

end Feit.SelectorAutomorphismGeometryR2

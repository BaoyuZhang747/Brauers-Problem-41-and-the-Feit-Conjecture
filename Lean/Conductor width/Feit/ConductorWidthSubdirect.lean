import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Pi.Lemmas

/-! Group-theoretic ingredients of the primitive product lemma. -/
noncomputable section
namespace Feit.ConductorWidth

theorem surjective_simple_isomorphism {A S : Type*} [Group A] [Group S]
    [IsSimpleGroup A] [Nontrivial S] (f : A →* S) (hf : Function.Surjective f) :
    Nonempty (A ≃* S) := by
  rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with hb | ht
  · exact ⟨MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hb, hf⟩⟩
  · obtain ⟨s, hs⟩ := exists_ne (1 : S)
    obtain ⟨a, rfl⟩ := hf s
    exact (hs (show f a = 1 from (show a ∈ f.ker by rw [ht]; trivial))).elim

theorem surjective_pi_has_surjective_factor {I : Type*} [Finite I] [DecidableEq I]
    (A : I → Type*) [∀ i, Group (A i)] {S : Type*} [Group S] [IsSimpleGroup S]
    (f : (∀ i, A i) →* S) (hf : Function.Surjective f) :
    ∃ i, Function.Surjective (f.comp (MonoidHom.mulSingle A i)) := by
  classical
  have hn (i : I) : (f.comp (MonoidHom.mulSingle A i)).range.Normal := by
    constructor
    intro y hy s
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := hf s
    refine ⟨x i * a * (x i)⁻¹, ?_⟩
    change f (Pi.mulSingle i (x i * a * (x i)⁻¹)) =
      f x * f (Pi.mulSingle i a) * (f x)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.mulSingle_eq_of_ne h]
  by_contra h
  push_neg at h
  have hb (i : I) : (f.comp (MonoidHom.mulSingle A i)).range = ⊥ := by
    rcases (hn i).eq_bot_or_eq_top with hb | ht
    · exact hb
    · exact (h i (MonoidHom.range_eq_top.mp ht)).elim
  have hall (x : ∀ i, A i) : f x = 1 := by
    apply show x ∈ f.ker from ?_
    apply Subgroup.pi_mem_of_mulSingle_mem x
    intro i
    have hm : f (Pi.mulSingle i (x i)) ∈ (f.comp (MonoidHom.mulSingle A i)).range :=
      ⟨x i, rfl⟩
    simpa [hb i] using hm
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  obtain ⟨x, rfl⟩ := hf s
  exact hs (hall x)

theorem no_surjective_pi_of_nonisomorphic {I : Type*} [Finite I]
    (A : I → Type*) [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)]
    {S : Type*} [Group S] [IsSimpleGroup S]
    (hne : ∀ i, ¬ Nonempty (A i ≃* S)) (f : (∀ i, A i) →* S) :
    ¬ Function.Surjective f := by
  classical
  intro hf
  obtain ⟨i, hi⟩ := surjective_pi_has_surjective_factor A f hf
  exact hne i (surjective_simple_isomorphism _ hi)

theorem subdirect_product_eq_top {A S : Type*} [Group A] [Group S]
    [IsSimpleGroup S] (H : Subgroup (A × S))
    (hA : Function.Surjective (Prod.fst ∘ H.subtype))
    (hS : Function.Surjective (Prod.snd ∘ H.subtype))
    (hno : ∀ f : A →* S, ¬ Function.Surjective f) : H = ⊤ := by
  let K : Subgroup S := H.comap (MonoidHom.inr A S)
  have hn : K.Normal := by
    constructor
    intro s hs t
    obtain ⟨x, hx⟩ := hS t
    have h := H.mul_mem (H.mul_mem x.property hs) (H.inv_mem x.property)
    change (1, t * s * t⁻¹) ∈ H
    simpa [← hx, Prod.mul_def] using h
  rcases hn.eq_bot_or_eq_top with hb | ht
  · let f : H →* A := (MonoidHom.fst A S).comp H.subtype
    have hi : Function.Injective f := by
      apply (MonoidHom.ker_eq_bot_iff f).mp
      apply bot_unique
      intro x hx
      have hfirst : x.val.1 = 1 := hx
      have hs : x.val.2 ∈ K := by
        change (1, x.val.2) ∈ H
        simpa only [← hfirst] using x.property
      have hsecond : x.val.2 = 1 := by simpa [hb] using hs
      apply Subtype.ext
      exact Prod.ext hfirst hsecond
    let e : H ≃* A := MulEquiv.ofBijective f ⟨hi, hA⟩
    let q : A →* S := ((MonoidHom.snd A S).comp H.subtype).comp e.symm.toMonoidHom
    exact (hno q (hS.comp e.symm.surjective)).elim
  · apply top_unique
    rintro ⟨a, s⟩ _
    obtain ⟨x, hx⟩ := hA a
    have hm : (1, x.val.2⁻¹ * s) ∈ H := by
      exact (show x.val.2⁻¹ * s ∈ K by rw [ht]; trivial)
    have hp := H.mul_mem x.property hm
    simpa [← hx, Prod.mul_def] using hp

end Feit.ConductorWidth

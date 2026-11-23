import Feit.C2RegularCentralLineR40
import Mathlib.GroupTheory.SemidirectProduct

/-! The actual lower carrier in the field-automorphism ambient for the
regular odd-C2 branch. Its group, line, intersection and supplement are
constructed from the original centre, unipotent subgroup and trace line. -/
noncomputable section
namespace Feit.C2RegularLowerCarrierR40

/-- The same central/trace line extends trivially on the field factor. -/
theorem exists_lower_carrier {N Q : Type*} [Group N] [Group Q]
    (U : Subgroup N) (rho : OrdinaryIrreducibleCharacter N)
    (hZ : Nat.card (Subgroup.center N) = 2) (hU : Odd (Nat.card U))
    (lambda : U →* ℂˣ) (phi : Q →* MulAut N)
    (hUstable : ∀ q : Q, ∀ u : U, phi q (u : N) ∈ U)
    (hZfixed : ∀ q : Q, ∀ z : Subgroup.center N, phi q (z : N) = (z : N))
    (hline : ∀ q : Q, ∀ u : U,
      lambda ⟨phi q (u : N), hUstable q u⟩ = lambda u) :
    ∃ H : Subgroup (N ⋊[phi] Q), ∃ Y : H →* ℂˣ,
      H.comap SemidirectProduct.inl = Subgroup.center N ⊔ U ∧
      (∀ a : N ⋊[phi] Q, a ∈ H ↔ a.left ∈ Subgroup.center N ⊔ U) ∧
      (∀ a : N ⋊[phi] Q, ∃ n : N, ∃ h : H,
        a = SemidirectProduct.inl n * (h : N ⋊[phi] Q)) ∧
      (Subgroup.center N ⊔ U ≠ ⊤ → H ≠ ⊤) ∧
      characterField (fun h => (Y h : ℂ)) =
        characterField (fun u => (lambda u : ℂ)) ∧
      (∀ z : Subgroup.center N, ∀ u : U, ∀ q : Q,
        ∃ h : H, (h : N ⋊[phi] Q) =
          SemidirectProduct.inl ((z : N) * (u : N)) * SemidirectProduct.inr q ∧
          Y h = rho.centralCharacter z * lambda u) := by
  classical
  let M : Subgroup N := Subgroup.center N ⊔ U
  obtain ⟨e, he, beta, hb, hfield⟩ :=
    C2RegularCentralLineR40.exists_central_line U rho hZ hU lambda
  have hstable (q : Q) (m : M) : phi q (m : N) ∈ M := by
    obtain ⟨z, hz, u, hu, hzu⟩ := Subgroup.mem_sup_of_normal_left.mp m.property
    rw [← hzu, map_mul, hZfixed q ⟨z, hz⟩]
    exact Subgroup.mul_mem_sup hz (hUstable q ⟨u, hu⟩)
  have hbeta (q : Q) (m : M) :
      beta ⟨phi q (m : N), hstable q m⟩ = beta m := by
    obtain ⟨⟨z, u⟩, rfl⟩ := e.surjective m
    have hp : (⟨phi q (e (z, u) : N), hstable q (e (z, u))⟩ : M) =
        e (z, ⟨phi q (u : N), hUstable q u⟩) := by
      apply Subtype.ext
      change phi q (e (z, u) : N) =
        (e (z, ⟨phi q (u : N), hUstable q u⟩) : N)
      rw [he z u, map_mul, hZfixed q z,
        he z ⟨phi q (u : N), hUstable q u⟩]
    rw [hp, hb, hline, hb]
  let H : Subgroup (N ⋊[phi] Q) :=
    { carrier := {a | a.left ∈ M}
      one_mem' := M.one_mem
      mul_mem' := by
        intro a b ha hb
        exact M.mul_mem ha (hstable a.right ⟨b.left, hb⟩)
      inv_mem' := by
        intro a ha
        exact hstable a.right⁻¹ ⟨a.left⁻¹, M.inv_mem ha⟩ }
  let Y : H →* ℂˣ :=
    { toFun := fun h => beta ⟨(h : N ⋊[phi] Q).left, h.property⟩
      map_one' := beta.map_one
      map_mul' := by
        intro a b
        change beta ⟨(a : N ⋊[phi] Q).left *
          phi (a : N ⋊[phi] Q).right (b : N ⋊[phi] Q).left, _⟩ = _
        have hp : (⟨(a : N ⋊[phi] Q).left *
            phi (a : N ⋊[phi] Q).right (b : N ⋊[phi] Q).left,
              M.mul_mem a.property
                (hstable (a : N ⋊[phi] Q).right ⟨(b : N ⋊[phi] Q).left, b.property⟩)⟩ : M) =
            (⟨(a : N ⋊[phi] Q).left, a.property⟩ : M) *
              ⟨phi (a : N ⋊[phi] Q).right (b : N ⋊[phi] Q).left,
                hstable (a : N ⋊[phi] Q).right ⟨(b : N ⋊[phi] Q).left, b.property⟩⟩ :=
          Subtype.ext rfl
        rw [hp, map_mul]
        exact congrArg (fun v : ℂˣ =>
          beta ⟨(a : N ⋊[phi] Q).left, a.property⟩ * v)
          (hbeta (a : N ⋊[phi] Q).right ⟨(b : N ⋊[phi] Q).left, b.property⟩) }
  refine ⟨H, Y, ?_, (fun _ => Iff.rfl), ?_, ?_, ?_, ?_⟩
  · ext n
    rfl
  · intro a
    refine ⟨a.left, ⟨SemidirectProduct.inr a.right, M.one_mem⟩, ?_⟩
    exact (SemidirectProduct.inl_left_mul_inr_right a).symm
  · intro hM hH
    apply hM
    apply top_unique
    intro n _
    have hn : (SemidirectProduct.inl n : N ⋊[phi] Q) ∈ H := by
      rw [hH]
      exact Subgroup.mem_top _
    exact hn
  · apply Eq.trans _ hfield
    apply le_antisymm
    · apply characterField_le_iff.mpr
      intro h
      exact mem_characterField (fun m => (beta m : ℂ))
        ⟨(h : N ⋊[phi] Q).left, h.property⟩
    · apply characterField_le_iff.mpr
      intro m
      exact mem_characterField (fun h => (Y h : ℂ))
        ⟨SemidirectProduct.inl (m : N), m.property⟩
  · intro z u q
    let h : H := ⟨⟨(z : N) * (u : N), q⟩, Subgroup.mul_mem_sup z.property u.property⟩
    refine ⟨h, SemidirectProduct.mk_eq_inl_mul_inr q ((z : N) * (u : N)), ?_⟩
    change beta ⟨(z : N) * (u : N), _⟩ = rho.centralCharacter z * lambda u
    have hp : (⟨(z : N) * (u : N), Subgroup.mul_mem_sup z.property u.property⟩ : M) =
        e (z, u) := Subtype.ext (he z u).symm
    rw [hp]
    exact hb z u

end Feit.C2RegularLowerCarrierR40

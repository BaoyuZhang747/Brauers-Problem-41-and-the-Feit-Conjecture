import Feit.TwiceOddLowerCharacterR2

/-! Transport the selected Sylow constituent's actual invariance to the
literal lower group H = DQ. The actual central scalar group D acts trivially
by conjugation. No H-invariance is supplied as a premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddLowerInvarianceR2
open TwiceOddOperatorCoverR2 TwiceOddSylowCoverR2 TwiceOddLowerCharacterR2
open CoprimeMultiplicitySourceGeometryR2 TwiceOddSourceSelectionR2

private theorem invariant_of_central_sup {G : Type*} [Group G]
    (N D Q : Subgroup G) [N.Normal] (hD : D ≤ Subgroup.center G)
    (f : (N ⊓ (D ⊔ Q) : Subgroup G) → ℂ)
    (hf : ∀ (q : Q) x,
      f (intersectionAction N (D ⊔ Q) ⟨q.val, (show Q ≤ D ⊔ Q from le_sup_right) q.property⟩ x) = f x)
    (h : (D ⊔ Q : Subgroup G)) (x : (N ⊓ (D ⊔ Q) : Subgroup G)) :
    f (intersectionAction N (D ⊔ Q) h x) = f x := by
  let : D.Normal := TwiceOddCentralSylowGeometryR2.central_normal D hD
  obtain ⟨d, hd, q, hq, he⟩ := Subgroup.mem_sup_of_normal_left.mp h.property
  have ha : intersectionAction N (D ⊔ Q) h x =
      intersectionAction N (D ⊔ Q) ⟨q, (show Q ≤ D ⊔ Q from le_sup_right) hq⟩ x := by
    apply Subtype.ext
    simp only [intersectionAction_coe]
    rw [← he, mul_inv_rev]
    have hc := Subgroup.mem_center_iff.mp (hD hd) (q * x.val * q⁻¹)
    calc
      d * q * x.val * (q⁻¹ * d⁻¹) = d * (q * x.val * q⁻¹) * d⁻¹ := by group
      _ = (q * x.val * q⁻¹) * d * d⁻¹ := by rw [← hc]
      _ = q * x.val * q⁻¹ := by group
  rw [ha]
  exact hf ⟨q, hq⟩ x

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))
  (hZ : Nat.card (Subgroup.center T) = 2)
  (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s)

variable (hstable : ∀ q : sylow χ R hχ hfaithful B,
  ∀ n ∈ (normalSylow χ R hχ hfaithful B).toSubgroup,
    conjugationAction (N χ R hχ hfaithful B) q.val n ∈
      (normalSylow χ R hχ hfaithful B).toSubgroup)

/-- The literal subgroup-coordinate isomorphism intertwines the actual
restricted conjugation action with conjugation on the intersection. -/
theorem intersectionEquiv_action (q : sylow χ R hχ hfaithful B)
    (x : normalSylow χ R hχ hfaithful B) :
    TwiceOddSylowCoverR2.intersectionEquiv χ R hχ hfaithful B hZ s hd hs
      (restrictedAction (normalSylow χ R hχ hfaithful B).toSubgroup
        ((conjugationAction (N χ R hχ hfaithful B)).domRestrict
          (sylow χ R hχ hfaithful B).toSubgroup) hstable q x) =
    intersectionAction (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B)
      ⟨q.val, (show (sylow χ R hχ hfaithful B).toSubgroup ≤ lower χ R hχ hfaithful B
        from le_sup_right) q.property⟩
      (TwiceOddSylowCoverR2.intersectionEquiv χ R hχ hfaithful B hZ s hd hs x) := by
  apply Subtype.ext
  rw [intersectionEquiv_val, intersectionAction_coe, intersectionEquiv_val]
  rfl

/-- Fixedness under the actual selected Sylow action gives fixedness under
all of H. The extension from Q to DQ uses centrality of the actual D. -/
theorem lowerCharacter_invariant (ψ : Irr (normalSylow χ R hχ hfaithful B))
    (hψ : ∀ q x,
      ψ (restrictedAction (normalSylow χ R hχ hfaithful B).toSubgroup
        ((conjugationAction (N χ R hχ hfaithful B)).domRestrict
          (sylow χ R hχ hfaithful B).toSubgroup) hstable q x) = ψ x)
    (h : lower χ R hχ hfaithful B)
    (x : (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B))) :
    lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ
      (intersectionAction (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) h x) =
        lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ x := by
  apply invariant_of_central_sup (N χ R hχ hfaithful B) (D χ R hχ hfaithful B)
    (sylow χ R hχ hfaithful B).toSubgroup
    (centralizer_le_center χ R hχ hfaithful B)
    (lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ) _ h x
  intro q y
  obtain ⟨z, rfl⟩ := (TwiceOddSylowCoverR2.intersectionEquiv
    χ R hχ hfaithful B hZ s hd hs).surjective y
  exact (congrArg (fun w => lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ w)
    (intersectionEquiv_action χ R hχ hfaithful B hZ s hd hs hstable q z).symm).trans
      ((lowerCharacter_intersectionEquiv χ R hχ hfaithful B hZ s hd hs ψ _).trans
        ((hψ q z).trans (lowerCharacter_intersectionEquiv χ R hχ hfaithful B hZ s hd hs ψ z).symm))

end Feit.TwiceOddLowerInvarianceR2

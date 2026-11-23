import Feit.SwappedFiniteFieldCarrier
import Feit.CyclicCarrierValueField

/-! A finite-field torus element of prescribed order, its prescribed primitive
linear-character value, and all actual semidirect norm lifts. No algebraic
group embedding or centralizer identity is assumed to have been proved. -/

noncomputable section
namespace Feit.FiniteFieldNormLine

variable (K : Type*) [Field K] [Finite K]

theorem exists_unit_order {B : ℕ} (hB : B ∣ Nat.card K - 1) :
    ∃ d : Kˣ, orderOf d = B := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hu0 : orderOf u ≠ 0 := by rw [hu]; exact Nat.card_pos.ne'
  have hBu : B ∣ orderOf u := by rw [hu, Nat.card_units]; exact hB
  exact ⟨u ^ (orderOf u / B), orderOf_pow_orderOf_div hu0 hBu⟩

def generator (d : Kˣ) : Subgroup.zpowers d := ⟨d, Subgroup.mem_zpowers d⟩

theorem generator_generates (d : Kˣ) (x : Subgroup.zpowers d) :
    x ∈ Subgroup.zpowers (generator K d) := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp x.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩

theorem generator_order (d : Kˣ) : orderOf (generator K d) = orderOf d :=
  (orderOf_injective (Subgroup.zpowers d).subtype Subtype.val_injective (generator K d)).symm

/-- The torus line and every norm lift are constructed, with exactly the
prescribed primitive root as the generator value. -/
theorem exists_line_and_lifts
    (E : Type*) [Field E] [Algebra K E] [Finite E]
    (p : ℕ) (hcard : Nat.card K = p ^ 2)
    {B : ℕ} (hBpos : 0 < B) (hB : B ∣ p ^ 2 - 1)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) B) :
    ∃ d : Kˣ, orderOf d = B ∧
      ∃ β : Subgroup.zpowers d →* ℂˣ,
        β (generator K d) = ζ ∧
        characterField (fun x => (β x : ℂ)) = cyclotomicField B ∧
        ∀ j : ℕ, ∃ h : SwappedFiniteFieldCarrier.Extension K E p hcard,
          h.right = Multiplicative.ofAdd (1 : ZMod (SwappedFiniteFieldCarrier.period K E)) ∧
          h ^ SwappedFiniteFieldCarrier.period K E =
            SemidirectProduct.inl (SwappedFiniteFieldCarrier.basePair K E p (d ^ j)) ∧
          ∀ b : Kˣ, Commute h (SemidirectProduct.inl (SwappedFiniteFieldCarrier.basePair K E p b)) := by
  obtain ⟨d, hd⟩ := exists_unit_order K (by simpa only [hcard] using hB)
  have hord : orderOf (generator K d) = B := (generator_order K d).trans hd
  let β := CyclicCarrierValueField.cyclicLine (generator K d)
    (generator_generates K d) ζ hζ hord
  refine ⟨d, hd, β, ?_, ?_, ?_⟩
  · exact CyclicCarrierValueField.cyclicLine_generator _ _ _ _ _
  · exact CyclicCarrierValueField.cyclicLine_field _ _ hBpos _ _ _
  · intro j
    exact SwappedFiniteFieldCarrier.exists_lift K E p hcard (d ^ j)

end Feit.FiniteFieldNormLine

import Feit.FiniteInductionPairingR3

/-! Genuine normalized averaging over the kernel of a split finite-group
projection. For a rational parabolic this is its HC restriction function.
Its adjunction with ordinary induction is proved from actual finite sums and
the existing finite Frobenius reciprocity, without a published HC premise. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteGroupHCAveragingR6

variable {P L : Type*} [Group P] [Group L]
  (π : P →* L) (s : L →* P) (hs : ∀ l, π (s l) = l)

/-- The literal kernel-times-section decomposition, as a finite-set equivalence. -/
def splitEquiv : π.ker × L ≃ P where
  toFun u := u.1.val * s u.2
  invFun p := (⟨p * (s (π p))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩, π p)
  left_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      simp [MonoidHom.mem_ker.mp u.1.property, hs]
    · simp [MonoidHom.mem_ker.mp u.1.property, hs]
  right_inv p := by simp

@[simp] theorem splitEquiv_apply (u : π.ker) (l : L) :
    splitEquiv π s hs (u,l) = u.val * s l := rfl

include s hs in
theorem card_split [Finite P] [Finite L] : Nat.card P = Nat.card π.ker * Nat.card L := by
  rw [← Nat.card_congr (splitEquiv π s hs), Nat.card_prod]

/-- The actual averaging function; no operator is supplied as a premise. -/
def average [Finite P] (f : P → ℂ) (l : L) : ℂ := by
  classical
  letI : Fintype π.ker := Fintype.ofFinite _
  exact (Nat.card π.ker : ℂ)⁻¹ * ∑ u : π.ker, f (u.val * s l)

include hs in
theorem pairing_inflation [Finite P] [Finite L] (f : P → ℂ) (η : L → ℂ) :
    characterInnerProduct (fun p => η (π p)) f =
      characterInnerProduct η (average π s f) := by
  classical
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype L := Fintype.ofFinite _
  letI : Fintype π.ker := Fintype.ofFinite _
  have hsum : (∑ p : P, f p * η (π p⁻¹)) =
      ∑ l : L, ∑ u : π.ker, f (u.val * s l) * η l⁻¹ := by
    rw [← Equiv.sum_comp (splitEquiv π s hs)]
    simp only [Fintype.sum_prod_type, splitEquiv_apply, map_inv, map_mul,
      MonoidHom.mem_ker.mp, hs, one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro u _
    rw [MonoidHom.mem_ker.mp u.property, one_mul]
  unfold characterInnerProduct
  rw [card_split π s hs, Nat.cast_mul, hsum]
  unfold average
  simp only [mul_inv_rev, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Conjugation preserves the literal kernel, without a chosen orbit action. -/
def kernelConjugate (a : P) : Equiv.Perm π.ker where
  toFun u := ⟨a * u.val * a⁻¹, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp u.property]⟩
  invFun u := ⟨a⁻¹ * u.val * a, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp u.property]⟩
  left_inv u := by apply Subtype.ext; simp [mul_assoc]
  right_inv u := by apply Subtype.ext; simp [mul_assoc]

@[simp] theorem kernelConjugate_val (a : P) (u : π.ker) :
    (kernelConjugate π a u).val = a * u.val * a⁻¹ := rfl

theorem average_conj [Finite P] (f : P → ℂ)
    (hf : ∀ a x, f (a*x*a⁻¹) = f x) (a l : L) :
    average π s f (a*l*a⁻¹) = average π s f l := by
  classical
  letI : Fintype π.ker := Fintype.ofFinite _
  unfold average
  congr 1
  rw [← Equiv.sum_comp (kernelConjugate π (s a))]
  apply Finset.sum_congr rfl
  intro u _
  simp only [kernelConjugate_val, map_mul, map_inv]
  have he : (s a * u.val * (s a)⁻¹) * (s a * s l * (s a)⁻¹) =
      s a * (u.val * s l) * (s a)⁻¹ := by group
  rw [he, hf]

section Ambient
variable {G : Type*} [Group G] [Finite G] [Finite L]
  (H : Subgroup G) (πH : H →* L) (sH : L →* H) (hsH : ∀ l, πH (sH l) = l)

/-- The actual parabolic-style restriction of an ambient class function. -/
def restriction (f : G → ℂ) : L → ℂ := average πH sH (fun p => f p.val)

theorem restriction_irr_conj (ρ : Irr G) (a l : L) :
    restriction H πH sH ρ (a*l*a⁻¹) = restriction H πH sH ρ l := by
  apply average_conj
  intro b x
  exact ρ.apply_conj x.val b.val

include hsH in
theorem induced_pairing (ρ : Irr G) (η : Irr L) :
    characterInnerProduct ρ
      (inducedCharacterFunction H (fun p => η (πH p))) =
    characterInnerProduct (restriction H πH sH ρ) η := by
  letI : Fintype G := Fintype.ofFinite _
  letI : Fintype L := Fintype.ofFinite _
  have hi := FiniteInductionPairingR3.induced_representation H
    (η.realization.representation.comp πH) ρ.realization.representation
  change characterInnerProduct
      (inducedCharacterFunction H (fun p => η.realization.character (πH p)))
      ρ.realization.character =
    characterInnerProduct (fun p => η.realization.character (πH p))
      (fun p => ρ.realization.character p.val) at hi
  simp only [Irr.realization_character] at hi
  rw [characterInnerProduct_comm ρ, hi]
  exact (pairing_inflation πH sH hsH (fun p => ρ p.val) η).trans
    (characterInnerProduct_comm _ _)

end Ambient
end Feit.FiniteGroupHCAveragingR6

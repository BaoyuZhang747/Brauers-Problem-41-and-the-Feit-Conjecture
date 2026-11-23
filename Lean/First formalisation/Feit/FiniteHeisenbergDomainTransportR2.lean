import Feit.FiniteHeisenbergCharacterR2
import Feit.IrrGaloisActions

/-!
# Genuine automorphism transport of finite Heisenberg characters

An automorphism preserving the actual subgroup restricts to it. Forward
pullback of the linear character preserves the concrete Heisenberg hypotheses,
and the constructed character is the actual forward domain pullback. In
particular the two characters have exactly the same stabilizer. No extension
to an automorphism group or geometric covariance is assumed or asserted.
-/

noncomputable section
open scoped Classical commutatorElement

namespace Feit.FiniteHeisenbergDomainTransportR2

open FiniteHeisenbergCharacterR2

variable {U : Type*} [Group U] (N : Subgroup U)
  (a : MulAut U) (hN : ∀ u : U, a u ∈ N ↔ u ∈ N)

/-- Restriction of a genuine subgroup-preserving automorphism. -/
def restriction : MulAut N where
  toFun n := ⟨a n, (hN n).mpr n.property⟩
  invFun n := ⟨a.symm n, (hN (a.symm n)).mp (by simp only [a.apply_symm_apply]; exact n.property)⟩
  left_inv n := Subtype.ext (a.symm_apply_apply n)
  right_inv n := Subtype.ext (a.apply_symm_apply n)
  map_mul' n m := Subtype.ext (a.map_mul n m)

@[simp] theorem restriction_coe (n : N) : (restriction N a hN n : U) = a n := rfl

variable [N.Normal]

theorem restriction_conjugation (u : U) (n : N) :
    restriction N a hN (conjugationAction N u n) =
      conjugationAction N (a u) (restriction N a hN n) := by
  apply Subtype.ext
  change a (u * n * u⁻¹) = a u * a n * (a u)⁻¹
  simp only [map_mul, map_inv]

variable [Finite U] (θ : N →* ℂˣ)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

/-- Forward pullback of the original unit-valued linear character. -/
def domainLine : N →* ℂˣ := θ.comp (restriction N a hN).toMonoidHom

include hinv in
omit [Finite U] in
theorem domainLine_invariant (u : U) (n : N) :
    domainLine N a hN θ (conjugationAction N u n) = domainLine N a hN θ n := by
  change θ (restriction N a hN (conjugationAction N u n)) = θ (restriction N a hN n)
  rw [restriction_conjugation, hinv]

include hradical in
omit [N.Normal] [Finite U] in
theorem domainLine_radical (u : U) (hu : u ∉ N) :
    ∃ v : U, domainLine N a hN θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1 := by
  obtain ⟨v, hv⟩ := hradical (a u) ((hN u).not.mpr hu)
  refine ⟨a.symm v, ?_⟩
  have he : restriction N a hN ⟨⁅u, a.symm v⁆, hcomm u (a.symm v)⟩ =
      ⟨⁅a u, v⁆, hcomm (a u) v⟩ := by
    apply Subtype.ext
    change a ⁅u, a.symm v⁆ = ⁅a u, v⁆
    simp only [map_commutatorElement, MulEquiv.apply_symm_apply]
  change θ (restriction N a hN _) ≠ 1
  rw [he]
  exact hv

/-- Constructed from the transported line and the derived hypotheses. -/
def domainCharacter : Irr U :=
  character N (domainLine N a hN θ) (domainLine_invariant N a hN θ hinv) hcomm
    (domainLine_radical N a hN θ hcomm hradical)

theorem domainCharacter_degree :
    (domainCharacter N a hN θ hinv hcomm hradical).degree =
      (character N θ hinv hcomm hradical).degree := by
  have h₁ := character_degree_sq N (domainLine N a hN θ)
    (domainLine_invariant N a hN θ hinv) hcomm (domainLine_radical N a hN θ hcomm hradical)
  have h₂ := character_degree_sq N θ hinv hcomm hradical
  change (domainCharacter N a hN θ hinv hcomm hradical).degree ^ 2 = N.index at h₁
  nlinarith

theorem domainCharacter_apply (u : U) :
    domainCharacter N a hN θ hinv hcomm hradical u = character N θ hinv hcomm hradical (a u) := by
  by_cases hu : u ∈ N
  · have h₁ := character_on_normal N (domainLine N a hN θ)
      (domainLine_invariant N a hN θ hinv) hcomm
      (domainLine_radical N a hN θ hcomm hradical) ⟨u, hu⟩
    have h₂ := character_on_normal N θ hinv hcomm hradical (restriction N a hN ⟨u, hu⟩)
    change domainCharacter N a hN θ hinv hcomm hradical u =
      ((domainCharacter N a hN θ hinv hcomm hradical).degree : ℂ) * _ at h₁
    rw [domainCharacter_degree] at h₁
    exact h₁.trans h₂.symm
  · have h₁ := character_off_normal N (domainLine N a hN θ)
      (domainLine_invariant N a hN θ hinv) hcomm
      (domainLine_radical N a hN θ hcomm hradical) u hu
    exact h₁.trans (character_off_normal N θ hinv hcomm hradical (a u) ((hN u).not.mpr hu)).symm

/-- `domainConjugate` uses forward pullback; the inverse-pullback left
action is obtained by applying this theorem to the inverse automorphism. -/
theorem domainCharacter_eq : domainCharacter N a hN θ hinv hcomm hradical =
    Irr.domainConjugate a (character N θ hinv hcomm hradical) := by
  ext u
  rw [Irr.domainConjugate_apply]
  exact domainCharacter_apply N a hN θ hinv hcomm hradical u

/-- The actual Heisenberg character stabilizer is exactly the stabilizer
of the original linear character among subgroup-preserving automorphisms. -/
theorem domain_fixed_iff :
    Irr.domainConjugate a (character N θ hinv hcomm hradical) =
      character N θ hinv hcomm hradical ↔ domainLine N a hN θ = θ := by
  constructor
  · intro he
    apply MonoidHom.ext
    intro n
    apply Units.ext
    have hv := congrArg (fun ψ : Irr U => ψ (n : U)) he
    rw [Irr.domainConjugate_apply] at hv
    have h₁ := character_on_normal N θ hinv hcomm hradical (restriction N a hN n)
    have h₂ := character_on_normal N θ hinv hcomm hradical n
    change character N θ hinv hcomm hradical (a n) = _ at h₁
    rw [h₁, h₂] at hv
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr
      (Irr.degree_pos (character N θ hinv hcomm hradical)).ne') hv
  · intro he
    rw [← domainCharacter_eq]
    apply eq_of_liesAbove N θ hinv hcomm hradical
    · have ht := character_liesAbove N (domainLine N a hN θ)
        (domainLine_invariant N a hN θ hinv) hcomm (domainLine_radical N a hN θ hcomm hradical)
      change Irr.LiesAbove N.subtype (line N (domainLine N a hN θ))
        (domainCharacter N a hN θ hinv hcomm hradical) at ht
      rw [he] at ht
      exact ht
    · exact character_liesAbove N θ hinv hcomm hradical

theorem domain_values_fixed_iff :
    (∀ u : U, character N θ hinv hcomm hradical (a u) =
      character N θ hinv hcomm hradical u) ↔
      ∀ n : N, θ (restriction N a hN n) = θ n := by
  constructor
  · intro h
    have hd : Irr.domainConjugate a (character N θ hinv hcomm hradical) =
        character N θ hinv hcomm hradical := by
      ext u
      simpa only [Irr.domainConjugate_apply] using h u
    exact fun n => DFunLike.congr_fun ((domain_fixed_iff N a hN θ hinv hcomm hradical).mp hd) n
  · intro h u
    have hd := (domain_fixed_iff N a hN θ hinv hcomm hradical).mpr (MonoidHom.ext h)
    simpa only [Irr.domainConjugate_apply] using congrArg (fun ψ : Irr U => ψ u) hd

end Feit.FiniteHeisenbergDomainTransportR2

import Feit.G2OriginalScalarMatchedPairR28
import Feit.OddDualityTheorem
import Feit.GroupSchemeFixedPointActionR8

/-! The nonsplit order-three isolated series of the original G2(p^f).
The independent dictionaries identify the literal field automorphism ambient
and the three original Jordan partition characters. Published Galois Jordan
covariance gives their rationality; ordinary isogeny covariance gives field
invariance, a separate source interpretation. The odd quotient, rational
extension, proper trivial lower and actual inertia are derived here. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalIsolatedOddR29
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14 G2OriginalScalarComplementR28
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- GLS field-automorphism recognition for the SAME original G2 group in
characteristic different from three; no character inertia is a field. -/
structure FieldRecognition {T : Type*} [Group T] (phi : MulAut T) (f : ℕ) where
  order : orderOf phi = f
  equivalence : Ambient phi ≃* MulAut T
  normal_value : ∀ g : T, equivalence (SemidirectProduct.inl g) = MulAut.conj g
  generator_value : equivalence (generatorElement phi) = phi

/-- The three actual order-three nonsplit Jordan partition labels.
Rationality and ordinary field invariance are distinct cited inputs. There
is no extension, matching pair, common return, or subgroup properness input. -/
structure NonsplitJordanRecognition {T : Type*} [Group T] (phi : MulAut T) where
  character : Fin 3 → Irr T
  injective : Function.Injective character
  rational : ∀ (i : Fin 3) (g : T), ∃ c : ℚ, character i g = (c : ℂ)
  field_invariant : ∀ (i : Fin 3) (g : T), character i (phi g) = character i g

theorem odd_of_power_mod_three (p f : ℕ) (hq : p ^ f % 3 = 2) : Odd f := by
  rcases Nat.even_or_odd f with he | ho
  · obtain ⟨k, hk⟩ := he
    have hb : p ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    have hcases : p ^ k % 3 = 0 ∨ p ^ k % 3 = 1 ∨ p ^ k % 3 = 2 := by omega
    rw [hk, pow_add, Nat.mul_mod] at hq
    rcases hcases with h | h | h <;> norm_num [h] at hq
  · exact ho

section Ambient
variable {T : Type*} [Group T] [Fintype T] (phi : MulAut T) (f : ℕ)
  (A : FieldRecognition phi f)

theorem equivalence_inr (t : Subgroup.zpowers phi) :
    A.equivalence (SemidirectProduct.inr t) = t.val := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp t.property
  have ht : t = generatorAut phi ^ z := Subtype.ext hz.symm
  rw [ht, map_zpow]
  change A.equivalence (generatorElement phi ^ z) = phi ^ z
  rw [map_zpow, A.generator_value]

theorem action_eq : CyclicLiftSourceTransportR14.action phi = A.equivalence.toMonoidHom := by
  apply MonoidHom.ext
  intro a
  change CyclicLiftSourceTransportR14.action phi a = A.equivalence a
  calc
    CyclicLiftSourceTransportR14.action phi a = MulAut.conj a.left * a.right.val := by
      apply MulEquiv.ext
      intro x
      exact CyclicLiftSourceTransportR14.action_apply phi a x
    _ = A.equivalence (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right) := by
      rw [map_mul, A.normal_value, equivalence_inr phi f A]
    _ = A.equivalence a := congrArg A.equivalence (SemidirectProduct.inl_left_mul_inr_right a)

include A in
theorem centralizer_eq_bot : Subgroup.centralizer (normal phi : Set (Ambient phi)) = ⊥ := by
  rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
  intro x y h
  apply A.equivalence.injective
  change A.equivalence.toMonoidHom x = A.equivalence.toMonoidHom y
  rw [← action_eq phi f A]
  exact congrArg (MulAut.congr (normalEquiv phi).symm) h

include A in
theorem action_image : (conjugationImage (normal phi)).map
    (MulAut.congr (normalEquiv phi).symm).toMonoidHom = ⊤ := by
  rw [← MonoidHom.range_comp]
  change (CyclicLiftSourceTransportR14.action phi).range = ⊤
  rw [action_eq phi f A]
  exact MonoidHom.range_eq_top.mpr A.equivalence.surjective

include A in
theorem stabilizer_eq_top (chi : Irr T) (hinv : ∀ g, chi (phi g) = chi g) :
    characterStabilizer chi = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨x, rfl⟩ := A.equivalence.surjective a
  intro g
  change chi (A.equivalence.toMonoidHom x g) = chi g
  rw [← action_eq phi f A, CyclicLiftSourceTransportR14.action_apply,
    Irr.apply_conj, character_zpowers_invariant phi chi hinv]

end Ambient

theorem original_realization
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]
    (hq : 3 ≤ p ^ f) (hqmod : p ^ f % 3 = 2)
    (A : FieldRecognition (automorphism (pointEnd L sigma) f hf) f)
    (J : NonsplitJordanRecognition (automorphism (pointEnd L sigma) f hf))
    (hcard : Nat.card (fixed (pointEnd L sigma) f) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (chi : Irr (fixed (pointEnd L sigma) f)) (hchi : ∃ i : Fin 3, J.character i = chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hBH : BrauerRealisationInput (outer (automorphism (pointEnd L sigma) f hf))) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) f)
      chi.realization (characterStabilizer chi)) := by
  classical
  let phi := automorphism (pointEnd L sigma) f hf
  obtain ⟨i, rfl⟩ := hchi
  have hRat := J.rational i
  have hinv := J.field_invariant i
  have hfield : (J.character i).field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro g
    obtain ⟨c, hc⟩ := hRat g
    rw [hc]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem c
  have hodd : Odd (Nat.card (Ambient phi ⧸ normal phi)) := by
    rw [quotient_card, A.order]
    exact odd_of_power_mod_three p f hqmod
  have hreal : ∀ n : normal phi, star (normalCharacter phi (J.character i) n) =
      normalCharacter phi (J.character i) n := by
    intro n
    obtain ⟨c, hc⟩ := hRat ((normalEquiv phi).symm n)
    rw [normalCharacter_apply, hc]
    simp
  obtain ⟨Z, _hZreal, hZfield, _hZunique⟩ := CharacterExtensions.unique_real_extension
    (normal phi) (normalCharacter phi (J.character i)) hodd hBA
    (normalCharacter_invariant phi (J.character i) hinv) hreal
  have hZnormal : ∀ g : fixed (pointEnd L sigma) f,
      Z.val (SemidirectProduct.inl g) = J.character i g := by
    intro g
    simpa only [normalEquiv_val, normalCharacter_apply, MulEquiv.symm_apply_apply] using
      Z.property (normalEquiv phi g)
  have hZbot : Z.val.field = ⊥ := hZfield.trans ((normalCharacter_field phi (J.character i)).trans hfield)
  have hZrat : ∀ g, ∃ c : ℚ, Z.val g = (c : ℂ) := by
    intro g
    have hv : Z.val g ∈ Z.val.field := mem_characterField (Z.val : Ambient phi → ℂ) g
    rw [hZbot] at hv
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hv
    exact ⟨c, by simpa using hc.symm⟩
  have hbig : 1 < Nat.card (fixed (pointEnd L sigma) f) := by
    have hq2 : 9 ≤ (p ^ f) ^ 2 := by simpa using pow_le_pow_left' hq 2
    have hq6 : 729 ≤ (p ^ f) ^ 6 := by simpa using pow_le_pow_left' hq 6
    have h2 : 8 ≤ (p ^ f) ^ 2 - 1 := by omega
    have h6 : 728 ≤ (p ^ f) ^ 6 - 1 := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hq6 h2) h6
    rw [hcard]
    omega
  have hnontrivial : Nontrivial (fixed (pointEnd L sigma) f) := by
    by_contra hn
    letI : Subsingleton (fixed (pointEnd L sigma) f) := not_nontrivial_iff_subsingleton.mp hn
    have hc : Nat.card (fixed (pointEnd L sigma) f) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    omega
  letI := hnontrivial
  exact ⟨G2OriginalScalarMatchedPairR28.realization phi (J.character i) Z.val hZnormal hZrat
    (geometry phi (centralizer_eq_bot phi f A)) (centralizer_eq_bot phi f A) hBA hBH
    (characterStabilizer (J.character i))
    ((action_image phi f A).trans (stabilizer_eq_top phi f A (J.character i) hinv).symm)⟩

end Feit.G2OriginalIsolatedOddR29

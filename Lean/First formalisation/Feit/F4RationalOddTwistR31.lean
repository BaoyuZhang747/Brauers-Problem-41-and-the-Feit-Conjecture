import Feit.G2PlusOriginalOddConclusionR29
import Feit.SameRootCyclotomicLineR29

/-! The odd factor uses one rational extension and one prescribed root line.
In the original minus case eta is the SAME -(alpha^m); its power and response
are supplied by the separate scalar deductions, not by a new source input.
The group A is the actual odd quotient preimage, including a trivial factor. -/
noncomputable section
namespace Feit.F4RationalOddTwistR31
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N)

/-- A single odd-factor extension retains every prescribed root response. -/
theorem exists_extension
    (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
    (hodd : Odd (Nat.card (A ⧸ N))) (hA : BrauerRealisationInput A)
    (hfield : theta.field = ⊥)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (eta : cyclotomicClosureˣ) (heta : eta ^ Nat.card (A ⧸ N) = 1)
    {I : Type*} (sigma : I → cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : I → A ⧸ N →* cyclotomicClosureˣ)
    (hell : ∀ i, ell i g = Units.map (sigma i).toMonoidHom eta / eta) :
    ∃ X : CharacterExtensions N theta, ∀ i,
      (∀ a : A, (sigma i (X.val.closureValue a) : ℂ) =
        ((ell i (QuotientGroup.mk' N a) : cyclotomicClosure) : ℂ) * X a) ∧
      Irr.galoisConjugate hA (sigma i) X.val = X.val.twist
        (((Units.map cyclotomicClosure.subtype.toMonoidHom).comp (ell i)).comp
          (QuotientGroup.mk' N)) := by
  classical
  letI : IsCyclic (A ⧸ N) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, (Subgroup.zpowers g).eq_top_iff'.mpr hg⟩
  have hreal (n : N) : star (theta n) = theta n := by
    have hn : theta n ∈ (⊥ : IntermediateField ℚ ℂ) := hfield ▸ mem_characterField theta n
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hn
    rw [← hr]
    simp
  obtain ⟨X0, _, hX0, _⟩ := unique_real_extension N theta hodd hA hinv hreal
  have hXfield : X0.val.field = ⊥ := hX0.trans hfield
  have hfixed (i : I) (a : A) : sigma i (X0.val.closureValue a) = X0.val.closureValue a := by
    have ha : X0 a ∈ (⊥ : IntermediateField ℚ ℂ) := hXfield ▸ mem_characterField X0.val a
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp ha
    have he : X0.val.closureValue a = (r : cyclotomicClosure) := by
      apply Subtype.ext
      simpa only [Irr.closureValue_coe, SubfieldClass.coe_ratCast, eq_ratCast] using hr.symm
    rw [he]
    exact map_ratCast (sigma i) r
  have horder : orderOf eta ∣ orderOf g := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    exact orderOf_dvd_of_pow_eq_one heta
  let nu : A ⧸ N →* cyclotomicClosureˣ := monoidHomOfForallMemZpowers hg horder
  have hnu : nu g = eta := monoidHomOfForallMemZpowers_apply_gen hg horder
  have hresponse (i : I) : (Units.map (sigma i).toMonoidHom).comp nu = ell i * nu := by
    apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, hnu, hell]
    exact (div_mul_cancel _ _).symm
  have hvalues (i : I) (x : A ⧸ N) : sigma i (nu x : cyclotomicClosure) =
      (ell i x : cyclotomicClosure) * (nu x : cyclotomicClosure) := by
    exact congrArg (fun t : A ⧸ N →* cyclotomicClosureˣ => (t x : cyclotomicClosure))
      (hresponse i)
  let nuC : A ⧸ N →* ℂˣ := (Units.map cyclotomicClosure.subtype.toMonoidHom).comp nu
  let X : CharacterExtensions N theta := nuC • X0
  have hclosure (a : A) : X.val.closureValue a =
      (nu (QuotientGroup.mk' N a) : cyclotomicClosure) * X0.val.closureValue a := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, IntermediateField.coe_mul]
    exact smul_apply N theta nuC X0 a
  have hreturn (i : I) (a : A) : (sigma i (X.val.closureValue a) : ℂ) =
      ((ell i (QuotientGroup.mk' N a) : cyclotomicClosure) : ℂ) * X a := by
    have h : sigma i (X.val.closureValue a) =
        (ell i (QuotientGroup.mk' N a) : cyclotomicClosure) * X.val.closureValue a := by
      rw [hclosure, map_mul, hvalues, hfixed, mul_assoc]
    simpa only [IntermediateField.coe_mul, Irr.closureValue_coe] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) h
  refine ⟨X, fun i => ⟨hreturn i, ?_⟩⟩
  ext a
  rw [Irr.galoisConjugate_apply, Irr.twist_apply]
  exact hreturn i a

end Feit.F4RationalOddTwistR31

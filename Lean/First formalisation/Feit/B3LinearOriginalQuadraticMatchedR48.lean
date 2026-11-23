import Feit.B3UnitaryFixedLowerR43
import Feit.E6CyclicSubgroupR38
import Feit.E8PhaseFieldAttachmentR37

/-! Original linear B3 quadratic lower construction. The raw injective
C4 x Cp matrix map in the original normal group and its prime-field
fixedness construct the proper lower carrier and prescribed product line.
The published standard Gauss evaluation gives the needed square-root
containment; fixed common returns and the literal covering pullback are
retained. The matrix embedding/prime-field dictionary and the same upper
coefficient model remain precise inputs, not reconstructed background. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3LinearOriginalQuadraticMatchedR48
open E6CyclicSubgroupR38 CyclicComplexPairingR3

variable {D U A E : Type*} [Group D] [Group U] [Group A] [Finite A]
  [Group E] [Finite E]

theorem original_quadratic_matched
    (S : Subgroup A) [S.Normal] (g : A)
    (hcomp : S.IsComplement' (Subgroup.zpowers g))
    (hcentral : Subgroup.centralizer (S : Set A) = ⊥)
    (d : D) (v : U) (p f : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hd : orderOf d = 4) (hv : orderOf v = p)
    (j : Subgroup.zpowers d × Subgroup.zpowers v →* S)
    (hj : Function.Injective j)
    (hfixed : ∀ x, Commute g (j x : A))
    (hnoncomm : ¬ IsMulCommutative S)
    (rho : OrdinaryIrreducibleCharacter S)
    (X : CharacterExtensions S (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (hXField : X.val.field ≤ IntermediateField.adjoin ℚ
      {((Real.sqrt ((p : ℝ) ^ f) : ℝ) : ℂ)})
    (heval : letI : NeZero p := ⟨hp.ne_zero⟩; let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun k => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (k ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (cover : E →* A) (L : Subgroup E) [L.Normal]
    (hLN : L ≤ S.comap cover)
    (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S hLN)) :
    ∃ M : Subgroup A, M = (S.subtype.comp j).range ∧ M < S ∧
    ∃ beta : M →* ℂˣ,
      characterField (fun x => (beta x : ℂ)) = cyclotomicField (4 * p) ∧
    ∃ P : CyclotomicMatchedPairData L ((CyclicNormCarrier.carrier M g).comap cover)
      (rho.pullback (MatchedSurjectivePullback.normalMap cover L S hLN) hsurj)
      (conjugationImage L),
      P.alpha.field = cyclotomicField (4 * p) ∧
      P.upperDimension = r ∧ HEq P.upper (R.comp cover) ∧ P.lowerDimension = 1 := by
  classical
  let inc := S.subtype.comp j
  let M := inc.range
  have hMN : M ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact (j x).property
  have hproper : M < S := by
    apply lt_of_le_of_ne hMN
    intro he
    apply hnoncomm
    refine ⟨⟨fun x y => ?_⟩⟩
    have hx : (x : A) ∈ M := he.symm ▸ x.property
    have hy : (y : A) ∈ M := he.symm ▸ y.property
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    apply Subtype.ext
    change (x : A) * (y : A) = (y : A) * (x : A)
    rw [← ha,← hb,← map_mul,← map_mul,mul_comm' a b]
  have hfix : g ∈ Subgroup.centralizer (M : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact (hfixed x).symm.eq
  obtain ⟨chi,hchi,hchiField⟩ := prescribed_line d 4 (by decide) hd
  obtain ⟨psi,hpsi,hpsiField⟩ := prescribed_line v p hp.pos hv
  let e := MonoidHom.ofInjective (f := inc) (Subtype.val_injective.comp hj : Function.Injective inc)
  let beta0 := chi.coprod psi
  let beta : M →* ℂˣ := beta0.comp e.symm.toMonoidHom
  have hcop : Nat.Coprime 4 p := by simpa using hodd.coprime_two_left.pow_left 2
  have hfield : characterField (fun x => (beta x : ℂ)) = cyclotomicField (4*p) := by
    change characterField ((fun x => (beta0 x : ℂ)) ∘ e.symm) = _
    rw [characterField_comp_eq_of_surjective _ _ e.symm.surjective]
    rw [show beta0 = chi.coprod psi from rfl,CyclicCarrierValueField.coprod_field,
      hchiField,hpsiField,cyclotomicField_sup (by decide) hp.pos,hcop.lcm_eq_mul]
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hsqrt : (Real.sqrt p : ℂ) ∈ cyclotomicField (4*p) :=
    E8PhaseFieldAttachmentR37.positive_sqrt_mem_of_standard_evaluation p heval
  have hI : Complex.I ∈ cyclotomicField (4*p) :=
    cyclotomicField_le_of_dvd (dvd_mul_right 4 p)
      (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one)
  have hXF : X.val.field ≤ characterField (fun x => (beta x : ℂ)) := by
    rw [hfield]
    exact hXField.trans (E8PhaseFieldAttachmentR37.quadratic_subfields p f _ hsqrt hI).1
  obtain ⟨P,hP,hr,hmodel,hlower⟩ :=
    B3UnitaryFixedLowerR43.exists_original_pullback S M g hcomp hMN hfix beta
      rho X R hR hXF hproper hcentral cover L hLN hsurj
  exact ⟨M,rfl,hproper,beta,hfield,P,hP.trans hfield,hr,hmodel,hlower⟩

end Feit.B3LinearOriginalQuadraticMatchedR48

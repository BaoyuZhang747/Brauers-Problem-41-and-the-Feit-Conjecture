import Feit.E7OrderSixRealMiddleR48
import Feit.E7RationalParentConductorR43

/-! The original order-six real-parent conductor step uses the SAME chosen
extension. The odd middle field is constructed by uniqueness, then the
retained quadratic source detector bounds that extension by24*f_2*p.
The precise original stable ordinary/block basic sets and published
reduction inputs are explicit. Parent real-quadratic fields and prime
support are intermediate inputs for the subsequent original-family binding;
no middle/ambient extension or final field bound is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixRealConductorR48
open NumberField CyclicSemidirectDetectorGeometry CharacterExtensions SourceCyclicConductorR2

variable {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (phi : A)
  (hsplit : N.IsComplement' (Subgroup.zpowers phi))

include hsplit in
theorem exists_same_real_parent_extension (a m : ℕ) (ho : orderOf phi=2^a*m)
    (hm : Odd m) (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hB : BrauerRealisationInput (overgroup N phi (2^a)))
    (rho : Irr N) (hreal : ∀ n, star (rho n)=rho n)
    (hinv : ∀ g : A, ∀ n : N, rho (MulAut.conjNormal g n)=rho n)
    (hquadratic : Module.finrank ℚ rho.field≤2)
    (p : ℕ) (hp : 0<p)
    (hbase : ∀ ell : ℕ, ell.Prime → ell≠2 → ¬ ell∣3*p →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 rho.field)=1)
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*p →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt N (complement phi m) rho ell (C ell hell))) :
    ∃ X : CharacterExtensions N rho,
      (restriction N rho (overgroup N phi (2^a)) le_sup_left X).val.field=rho.field ∧
      X.val.field≤cyclotomicField (24*2^a*p) ∧ X.val.conductor∣24*2^a*p := by
  let B := overgroup N phi (2^a)
  letI := overgroup_normal N phi hsplit (2^a)
  letI : IsCyclic (B ⧸ N.subgroupOf B) := overgroup_quotient_cyclic N phi hsplit _
  have hcomp : B.IsComplement' (complement phi m) :=
    SourceCyclicDetectorGroups.overgroup_complement N phi hsplit ho
      (SourceCyclicIntegralDetector.dyadic_coprime hm)
  letI : IsCyclic (complement phi m) := inferInstanceAs (IsCyclic (Subgroup.zpowers (phi^m)))
  letI : IsCyclic (A ⧸ B) := isCyclic_of_surjective
    (ComplementQuotientLines.quotientEquiv B (complement phi m) hcomp).toMonoidHom
    (ComplementQuotientLines.quotientEquiv B (complement phi m) hcomp).surjective
  have hodd : Odd (Nat.card (B ⧸ N.subgroupOf B)) := by
    rw [E7RationalParentConductorR43.middle_quotient_card N phi hsplit a m ho hm]
    exact hm
  obtain ⟨X,hfield⟩ := E7OrderSixRealMiddleR48.exists_extension_same_field_on_middle
    N rho B le_sup_left hodd hB hreal hinv
  let alpha := (restriction N rho B le_sup_left X).val
  have halpha (b : B) : alpha b=X (b : A) := restriction_apply N rho B le_sup_left X b
  have hext (n : N) : alpha ⟨n.val,(show N≤B from le_sup_left) n.property⟩=rho n := by
    rw [halpha]
    exact X.property n
  let Y : CharacterExtensions B alpha := ⟨X.val,fun b => (halpha b).symm⟩
  have hbound := quadratic_field_and_conductor N phi hsplit a m ho hm hA hN rho hinv
    hquadratic (3*p) (Nat.mul_pos (by decide) hp) hbase C hpublished hsets alpha hext hfield Y
  have he : 8*2^a*(3*p)=24*2^a*p := by ring
  refine ⟨X,hfield,?_⟩
  simpa only [he] using hbound

end Feit.E7OrderSixRealConductorR48

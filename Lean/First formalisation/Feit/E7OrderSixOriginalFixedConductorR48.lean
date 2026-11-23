import Feit.E7OrderSixAdjointParentR48
import Feit.E7OrderSixRealConductorR48

/-! The original fixed-parent conductor join. The same original Jordan
character is identified on the literal adjoint quotient N. Its proved
reality, twelfth-cyclotomic containment and degree at most two supply the
real-parent conductor theorem. Prime ramification is derived from the
actual cyclotomic containment, not supplied. The bound permits both rational
and real quadratic parents without assuming an exact Q(sqrt3) field.
Original kernel/trace, actor invariance and stable basic sets remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFixedConductorR48
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48
open NumberField CyclicSemidirectDetectorGeometry CharacterExtensions SourceCyclicConductorR2
open scoped IsMulCommutative
variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H] [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (eps : C) (hepsF : sigma eps=eps)
  (y u : D) (hy12 : y^12=1) (hy6 : y^6=iota eps)
  (hu : u*y*u⁻¹=y^11) (huF : F u=u)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U:=U) (W:=W) (I:=I) iota sigma F y M)
  (hcoprime : ∀ gamma : Gamma, (2*J.oddExponent gamma+1).Coprime 12)
  (weyl : ℕ → W) (label : I)
  (hprojection : ∀ m, (2*m+1).Coprime 12 → ∀ v,
    J.projection (J.conjugationLabel (y^(2*m+1)) (selectedOpposition u (2*m+1)) label) v=
      J.projection label (weyl m*v*(weyl m)⁻¹))

variable (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi 12)
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*J.oddExponent gamma+1))
  (hconjugation : (2*J.oddExponent closureConjugation+1)%12=11)
  {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal]
  (pi : H →* N) (hpi : Function.Surjective pi)
  (hkernel : pi.ker ≤ (J.character y label).realization.representation.ker)
  (S : Subgroup N) [S.Normal] [IsCyclic (N ⧸ S)]
  (normalMap : M →* S) (hNormalSurjective : Function.Surjective normalMap)
  (hNormal : ∀ m : M, (normalMap m : N)=pi (m : H))
  (rho : Irr S) (hRestriction : ∀ m : M, J.character y label (m : H)=rho (normalMap m))
  (hindex : Nat.card (N ⧸ S)=2) (hN : BrauerRealisationInput N)


variable (parent : Irr N)
  (hparent : ∀ h : H, parent (pi h)=J.character y label h)
  (phi : A) (hsplit : N.IsComplement' (Subgroup.zpowers phi))
  (a m : ℕ) (ho : orderOf phi=2^a*m) (hm : Odd m)
  (hA : BrauerRealisationInput A)
  (hB : BrauerRealisationInput (overgroup N phi (2^a)))
  (hinv : ∀ g : A, ∀ n : N, parent (MulAut.conjNormal g n)=parent n)
  (p : ℕ) (hp : 0<p)
  (Residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
  (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*p →
    letI : Fact ell.Prime := ⟨hell⟩
    (Residue ell hell).SerreLatticeIndependenceInput ∧
      (Residue ell hell).NavarroStableTraceInput N)
  (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell≠2 → ¬ ell∣3*p →
    letI : Fact ell.Prime := ⟨hell⟩
    Nonempty (BlockBasisAt N (complement phi m) parent ell (Residue ell hell)))

include hepsF hy12 hy6 hu huF hcoprime hprojection hxi hExponent hconjugation
  hpi hkernel hNormalSurjective hNormal hRestriction hindex hN hparent
  hsplit ho hm hA hB hinv hp hpublished hsets in
theorem exists_original_fixed_parent_extension :
    ∃ X : CharacterExtensions N parent,
      (restriction N parent (overgroup N phi (2^a)) le_sup_left X).val.field=parent.field ∧
      X.val.field≤cyclotomicField (24*2^a*p) ∧ X.val.conductor∣24*2^a*p := by
  obtain ⟨_,chiD,hD,_,hreal,hfield,hdegree⟩ :=
    E7OrderSixAdjointParentR48.original_descended_parent_data
      iota sigma F eps hepsF y u hy12 hy6 hu huF M J hcoprime weyl label hprojection
      xi hxi hExponent hconjugation pi hpi hkernel S normalMap hNormalSurjective
      hNormal rho hRestriction hindex hN
  have he : parent=Irr.ofOrdinary chiD := by
    apply Irr.ext
    intro n
    obtain ⟨h,rfl⟩ := hpi n
    exact (hparent h).trans (hD h).symm
  have hf : parent.field=chiD.field := by rw [he,Irr.field_ofOrdinary]
  have hrealParent (n : N) : star (parent n)=parent n := by
    simpa only [he,Irr.coe_ofOrdinary] using hreal n
  have hdegreeParent : Module.finrank ℚ parent.field≤2 := by rwa [hf]
  have hcyclotomic : parent.field≤cyclotomicField 12 := by rwa [hf]
  have hbase (ell : ℕ) (hell : ell.Prime) (h2 : ell≠2) (h3p : ¬ ell∣3*p) :
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 parent.field)=1 := by
    letI : Fact ell.Prime := ⟨hell⟩
    have h12 : ¬ ell∣12 := by
      intro hd
      have hd' : ell∣(2*2)*3 := by simpa using hd
      rcases hell.dvd_mul.mp hd' with h4|h3
      · rcases hell.dvd_mul.mp h4 with htwo|htwo
        · exact h2 (((Nat.dvd_prime (by decide)).mp htwo).resolve_left hell.ne_one)
        · exact h2 (((Nat.dvd_prime (by decide)).mp htwo).resolve_left hell.ne_one)
      · exact h3p (dvd_mul_of_dvd_left h3 p)
    exact CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
      12 ell h12 parent.field hcyclotomic
  exact E7OrderSixRealConductorR48.exists_same_real_parent_extension
    N phi hsplit a m ho hm hA hN hB parent hrealParent hinv hdegreeParent
    p hp hbase Residue hpublished hsets

end Feit.E7OrderSixOriginalFixedConductorR48

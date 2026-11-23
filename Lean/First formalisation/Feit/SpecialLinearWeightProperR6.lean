import Feit.GeneralLinearCentralizerDeterminantR6

/-! Properness in the actual ambient SL group, derived from the actual
GL=SL*centralizer factorization. The zero-weight model is identified with
all of SL and receives the literal weight-forgetting injection. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightProperR6
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open GeneralLinearCentralizerDeterminantR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

theorem special_ne_top (i₀ : I) (h : centralizer I w A≠⊤) : specialCentralizer I w A≠⊤ := by
  intro hs
  apply h
  apply top_unique
  intro g _
  obtain ⟨s,c,hsc⟩ := exists_special_centralizer_factor I w A i₀ g
  rw [← hsc]
  apply (centralizer I w A).mul_mem _ c.property
  change s∈specialCentralizer I w A
  rw [hs]
  trivial

theorem exists_special_outside (i₀ : I) (h : centralizer I w A≠⊤) :
    ∃ g : SpecialLinearGroup I A,g∉specialCentralizer I w A := by
  by_contra hn
  apply special_ne_top I w A i₀ h
  apply top_unique
  intro g _
  by_contra hg
  exact hn ⟨g,hg⟩

theorem special_zero_eq_top : specialCentralizer I (fun _ => 0) A=⊤ := by
  apply top_unique
  intro g _
  apply (mem_specialCentralizer I (fun _ => 0) A g).mpr
  intro i j hij
  exact (hij rfl).elim

def zeroEquiv : specialCentralizer I (fun _ => 0) A ≃* SpecialLinearGroup I A where
  toFun := Subtype.val
  invFun g := ⟨g,by rw [special_zero_eq_top];trivial⟩
  left_inv g := rfl
  right_inv g := rfl
  map_mul' g h := rfl

def forgetWeights : specialCentralizer I w A →* specialCentralizer I (fun _ => 0) A where
  toFun g := ⟨g.val,by rw [special_zero_eq_top];trivial⟩
  map_one' := rfl
  map_mul' g h := rfl

theorem forgetWeights_injective : Function.Injective (forgetWeights I w A) := by
  intro g h he
  apply Subtype.ext
  exact congrArg (fun x : specialCentralizer I (fun _ => 0) A => x.val) he

theorem zeroEquiv_forgetWeights (g : specialCentralizer I w A) :
    zeroEquiv I A (forgetWeights I w A g)=g.val := rfl

variable {A} {B : Type*} [CommRing B]

theorem forgetWeights_natural (f : A →+* B) (g : specialCentralizer I w A) :
    specialMap I (fun _ => 0) f (forgetWeights I w A g)=
      forgetWeights I w B (specialMap I w f g) := rfl

end Feit.SpecialLinearWeightProperR6

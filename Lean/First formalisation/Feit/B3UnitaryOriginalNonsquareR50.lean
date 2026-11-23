import Feit.B3OriginalQ3NonsquareActorR50

/-! The faithful GU3 branch may have an even field degree. Choose its
nonsquare in the original phi^(f2)-fixed subfield; the remaining degree is
odd. The existing norm identity proves that its image stays nonsquare,
and the same hyperbolic scaling is fixed by the actual field power.
Existing reflection/spinor and conjugation APIs then give the original
diagonal actor. The source identifies the actual fixed-subfield inclusion,
plane and pinned field power; no finite-field or orthogonal theory is rebuilt. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalNonsquareR50
open Matrix OddOrthogonalSpinorTorusR34

theorem original_odd_extension_nonsquare
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hodd : Odd (Module.finrank K F)) (d : K) (hd : ¬IsSquare d) :
    ¬IsSquare (algebraMap K F d) := by
  intro hs
  have hd0 : d≠0 := by
    intro he
    subst d
    exact hd ⟨0,by simp⟩
  have hn : IsSquare (d ^ Module.finrank K F) := by
    have h := hs.map (Algebra.norm K)
    simpa only [Algebra.norm_algebraMap] using h
  obtain ⟨m,hm⟩ := hodd
  have he : d ^ Module.finrank K F / (d^m)^2=d := by
    rw [hm,show 2*m+1=m*2+1 by omega,pow_add,pow_mul,pow_one]
    exact mul_div_cancel_left₀ d (pow_ne_zero _ (pow_ne_zero _ hd0))
  exact hd (he ▸ hn.div (IsSquare.sq (d^m)))

theorem exists_original_nonsquare
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    (hchar : ringChar K≠2) (hodd : Odd (Module.finrank K F)) :
    ∃ d : K, d≠0 ∧ ¬IsSquare d ∧ ¬IsSquare (algebraMap K F d) := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨d,?_,hd,original_odd_extension_nonsquare hodd d hd⟩
  intro he
  subst d
  exact hd ⟨0,by simp⟩

theorem original_scaling_not_in_kernel
    {F P D : Type*} [Field F] [Finite F] [Group P] [Group D]
    (matrix : P →* GL (Fin 2) F) (hmatrix : Function.Injective matrix)
    (reflection scaling : Fˣ → P)
    (hreflection : ∀ a, (matrix (reflection a) : Matrix (Fin 2) (Fin 2) F)=
      !![0,-((a⁻¹ : Fˣ) : F);-(a : F),0])
    (hscaling : ∀ a, (matrix (scaling a) : Matrix (Fin 2) (Fin 2) F)=
      !![(a : F),0;0,((a⁻¹ : Fˣ) : F)])
    (plane : P →* D) (theta : D →* SquareClasses F)
    (hreflectionNorm : ∀ a, theta (plane (reflection a))=
      QuotientGroup.mk' (powMonoidHom (α:=Fˣ) 2).range a)
    (d : Fˣ) (hd : ¬IsSquare (d : F)) : plane (scaling d)∉theta.ker := by
  intro hmem
  have he : theta (plane (scaling d))=1 := hmem
  rw [B3HyperbolicSpinorR45.scaling_spinor matrix hmatrix reflection scaling
    hreflection hscaling plane theta hreflectionNorm] at he
  obtain ⟨a,ha⟩ := (QuotientGroup.eq_one_iff d).mp he
  change a^2=d at ha
  apply hd
  refine ⟨(a : F),?_⟩
  have hv := congrArg (fun u : Fˣ => (u : F)) ha
  simpa only [Units.val_pow_eq_pow_val,pow_two,Units.val_mul] using hv.symm

def hyperbolicScaling {F : Type*} [Field F] (d : Fˣ) : Matrix (Fin 7) (Fin 7) F :=
  Matrix.diagonal (fun i => if i=0 then (d : F) else if i=6 then ((d⁻¹ : Fˣ) : F) else 1)

theorem original_actor_commutes
    {F D : Type*} [Field F] [Group D]
    (matrix : D →* GL (Fin 7) F) (hmatrix : Function.Injective matrix)
    (coefficient : F ≃+* F) (d : Fˣ) (hd : coefficient (d : F)=(d : F))
    (phiD : MulAut D)
    (hfield : ∀ x i j, (matrix (phiD x) : Matrix (Fin 7) (Fin 7) F) i j=
      coefficient ((matrix x : Matrix (Fin 7) (Fin 7) F) i j))
    (g : D) (hg : (matrix g : Matrix (Fin 7) (Fin 7) F)=hyperbolicScaling d)
    (S : Subgroup D) [S.Normal] (phiS : MulAut S)
    (hrestriction : ∀ s : S, (phiS s : D)=phiD s) :
    Commute (MulAut.conjNormal g : MulAut S) phiS := by
  have hfixed : phiD g=g := by
    apply hmatrix
    apply Units.ext
    ext i j
    rw [hfield,hg]
    by_cases hij : i=j
    · subst j
      by_cases hi : i=0
      · simp [hyperbolicScaling,Matrix.diagonal_apply,hi,hd]
      · by_cases hi6 : i=6 <;>
          simp [hyperbolicScaling,Matrix.diagonal_apply,hi,hi6,hd]
    · simp [hyperbolicScaling,Matrix.diagonal_apply,hij]
  apply MulEquiv.ext
  intro s
  apply Subtype.ext
  change g*(phiS s : D)*g⁻¹=(phiS (MulAut.conjNormal g s) : D)
  rw [hrestriction,hrestriction]
  change g*phiD (s : D)*g⁻¹=phiD (g*(s : D)*g⁻¹)
  rw [map_mul,map_mul,map_inv,hfixed]

set_option pp.maxSteps 20000 in
#check original_odd_extension_nonsquare
set_option pp.maxSteps 20000 in
#check exists_original_nonsquare
set_option pp.maxSteps 20000 in
#check original_scaling_not_in_kernel
set_option pp.maxSteps 20000 in
#check original_actor_commutes
end Feit.B3UnitaryOriginalNonsquareR50

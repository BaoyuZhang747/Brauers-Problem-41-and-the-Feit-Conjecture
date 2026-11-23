import Feit.E7MixedSameCoefficientSpaceR49
import Feit.E7MixedOriginalUpperR49
import Feit.E7MixedOriginalQuotientModelR49
import Feit.E7OrderSixCoefficientSignR49
import Feit.CyclicAutomorphismCharacters

/-! Generic given-chi/X upper assembly for exc:e7-mixed-factor-extension.
The same arbitrary characters in hypotheses(i)/(ii) select R/U once.
Their literal quotient sign and the native original quotient model derive
P's factor law; its normal trace remains the given rho. The historically
named coefficient-sign helper is generic and imports no family source.
No order-six census, Jordan source, field outcome or covariance input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedGivenUpperR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49 E7MixedUpperLinearizationR49

private theorem matrix_trace_of_extended_trace
    {K G i : Type*} [Field K] [Group G] [Fintype i] [DecidableEq i]
    (coeff : K→+*ℂ) (R : Representation K G (i→K)) (chi : G→ℂ)
    (hR : ∀ g, (coordinateScalarExtension coeff R).character g=chi g) (g : G) :
    coeff (Matrix.trace (representationMatrixOver R g : Matrix i i K))=chi g := by
  rw [representationMatrixOver_coe]
  have htr : Matrix.trace (LinearMap.toMatrixAlgEquiv' (R g))=R.character g :=
    (LinearMap.trace_eq_matrix_trace K (Pi.basisFun K i) (R g)).symm
  rw [htr]
  exact (coordinateScalarExtension_character (K:=K) (L:=ℂ) (G:=G) (m:=i)
    coeff R g).symm.trans (hR g)

variable {D : Type} [Group D] [Fintype D]
  (S : Subgroup D) [S.Normal] (eD : D⧸S ≃* C2)
  (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter D)
  (hchi : ∀ n : S, chi.character (n : D)=rho.character n)
  (phiS : MulAut S)
  (X : CharacterExtensions (normal phiS) (normalCharacter phiS (Irr.ofOrdinary rho)))
  (lambda : D⧸S →* ℂˣ) (hlambda : lambda≠1)
  (f : ℕ) [NeZero f] (hf : 2∣f) (act : Cf f→*MulAut D)
  (hstable : ∀ c, S.map (act c).toMonoidHom=S)
  (hphi : ∀ n : S, act (fieldGenerator f) (n : D)=(phiS n : D))
  (hperiod : orderOf phiS∣f)
  (hexchange : ∀ d : D, chi.character (act (fieldGenerator f) d)=
    (lambda (QuotientGroup.mk' S d) : ℂ)*chi.character d)
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (hN : N=S.map (SemidirectProduct.inl : D→*D ⋊[act] Cf f))
  (hD : BrauerRealisationInput D) (hA : BrauerRealisationInput (Ambient phiS))

include hchi hlambda hphi hperiod hexchange hD hA in
theorem exists_given_upper_data :
    ∃ (R : Representation cyclotomicClosure D (Fin chi.degree→cyclotomicClosure))
      (U : Representation cyclotomicClosure (Ambient phiS) (Fin chi.degree→cyclotomicClosure)),
      (∀ d, (coordinateScalarExtension cyclotomicClosure.subtype R).character d=chi.character d) ∧
      (∀ a, (coordinateScalarExtension cyclotomicClosure.subtype U).character a=X.val a) ∧
      (∀ n : S, U (SemidirectProduct.inl n)=R (n : D)) ∧
      IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)) ∧
      let P := upperMatrix f act (representationMatrixOver R)
        (representationMatrixOver U (generatorElement phiS))
      let model := E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
      P 1=1 ∧
      (∀ a b, P a*P b=scalar (signHom (-1 : cyclotomicClosureˣ) (by simp)
        (finiteCocycle N f hf model (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)))*P (a*b)) ∧
      (∀ n : S, ((Matrix.trace (P (SemidirectProduct.inl (n : D)) :
        Matrix (Fin chi.degree) (Fin chi.degree) cyclotomicClosure) : cyclotomicClosure) : ℂ)=
          rho.character n) := by
  classical
  have hX : ∀ n : S, X.val.realization.character (SemidirectProduct.inl n)=rho.character n := by
    intro n
    rw [Irr.realization_character]
    have h := X.property (normalEquiv phiS n)
    rw [normalCharacter_apply,MulEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨R,U,hR,hUtrace,hU,hRirr⟩ :=
    E7MixedSameCoefficientSpaceR49.exists_same_coefficient_space
      S phiS rho chi X.val.realization hchi hX hD hA
  letI := hRirr
  letI : Nonempty (Fin chi.degree) := ⟨⟨0,chi.degree_pos⟩⟩
  have hUX (a : Ambient phiS) :
      (coordinateScalarExtension cyclotomicClosure.subtype U).character a=X.val a := by
    rw [hUtrace,Irr.realization_character]
  let ellD : D→*ℂˣ := lambda.comp (QuotientGroup.mk' S)
  have hellS (n : S) : ellD (n : D)=1 := by
    change lambda (QuotientGroup.mk' S (n : D))=1
    have hn : QuotientGroup.mk' S (n : D)=1 := (QuotientGroup.eq_one_iff (n : D)).mpr n.property
    rw [hn,map_one]
  have hellne : ellD≠1 := by
    intro he
    apply hlambda
    apply MonoidHom.ext
    intro q
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective S q
    exact DFunLike.congr_fun he d
  let ell := LinearCharacterGalois.closure ellD
  let model := E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
  have hcoords (a : D ⋊[act] Cf f) : eD (QuotientGroup.mk' S a.left)=
      (model (QuotientGroup.mk' N a)).1 := by
    rw [E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk]
  have hfield (a : D ⋊[act] Cf f) : (model (QuotientGroup.mk' N a)).2=a.right := by
    rw [E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk]
  have hdiag : ∀ a : D ⋊[act] Cf f, ell a.left=
      signHom (-1 : cyclotomicClosureˣ) (by simp) ((model (QuotientGroup.mk' N a)).1) :=
    E7OrderSixCoefficientSignR49.original_coefficient_sign_model
      S eD ellD hellS hellne N f model (fun a => a.left) hcoords
  have hellnormal (n : S) : ell (n : D)=1 := by
    apply Units.ext
    apply Subtype.ext
    rw [LinearCharacterGalois.closure_coe,hellS]
    rfl
  have hforward (d : D) : (coordinateScalarExtension cyclotomicClosure.subtype R).character
      (act (fieldGenerator f) d)=((ell d : cyclotomicClosure) : ℂ)*
        (coordinateScalarExtension cyclotomicClosure.subtype R).character d := by
    rw [hR,hR,LinearCharacterGalois.closure_coe]
    exact hexchange d
  have hreverse (d : D) : (coordinateScalarExtension cyclotomicClosure.subtype R).character d=
      ((ell d : cyclotomicClosure) : ℂ)*
        (coordinateScalarExtension cyclotomicClosure.subtype R).character (act (fieldGenerator f) d) := by
    have hs := E7MixedOriginalUpperR49.original_diagonal_square
      f act N model (-1 : cyclotomicClosureˣ) (by simp) ell hdiag d
    have hsC : ((ell d : cyclotomicClosure) : ℂ)*((ell d : cyclotomicClosure) : ℂ)=1 := by
      have he := congrArg (fun z : cyclotomicClosureˣ => ((z : cyclotomicClosure) : ℂ)) hs
      simpa only [pow_two,Units.val_mul,Units.val_one,IntermediateField.coe_mul,
        IntermediateField.coe_one] using he
    rw [hforward,←mul_assoc,hsC,one_mul]
  have hcov := E7MixedOriginalCovarianceR49.original_prescribed_twisted_covariance
    cyclotomicClosure.subtype S R (act (fieldGenerator f)) phiS hphi U hU ell hellnormal hreverse
  have hellinv := E7MixedOriginalUpperR49.original_diagonal_invariant
    f act N model (-1 : cyclotomicClosureˣ) (by simp) ell hdiag (fieldGenerator f)
  have hT : representationMatrixOver U (generatorElement phiS)^f=1 := by
    obtain ⟨k,hk⟩ := hperiod
    rw [hk,pow_mul,E7MixedOriginalCovarianceR49.original_prescribed_period S phiS U,one_pow]
  refine ⟨R,U,hR,hUX,hU,hRirr,upperMatrix_one f act (representationMatrixOver R)
    (representationMatrixOver U (generatorElement phiS)),?_,?_⟩
  · exact original_upper_factor_law f hf act (representationMatrixOver R)
      (representationMatrixOver U (generatorElement phiS)) hT ell hcov hellinv N model
      (-1 : cyclotomicClosureˣ) (by simp) hfield hdiag
  · intro n
    rw [upperMatrix_normal]
    exact (matrix_trace_of_extended_trace (K:=cyclotomicClosure) (G:=D) (i:=Fin chi.degree)
      cyclotomicClosure.subtype R chi.character hR (n : D)).trans (hchi n)


set_option pp.maxSteps 20000 in
#check exists_given_upper_data
end Feit.E7MixedGivenUpperR49

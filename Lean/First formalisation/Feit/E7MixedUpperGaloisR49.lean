import Feit.E7MixedOriginalCovarianceR49
import Feit.E7MixedUpperProjectiveR49

/-! The original mixed upper Galois comparison. The SAME R and U retain their
literal common normal restriction. The native coefficient-field intertwiner
and Schur comparison turn their two trace returns into one return of the
already constructed P(d phi^k). No projective return matrix is an input.
The character-return line a is supplied by the retained extension torsor. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedUpperGaloisR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49

/-- The retained character-equivalence theorem, with the actual scalar twist. -/
theorem exists_twisted_coefficient_matrix
    {H K : Type} [Group H] [Finite H] [Field K]
    {r : ℕ} (coeff : K →+* ℂ)
    (U : Representation K H (Fin r → K))
    [IsIrreducible (coordinateScalarExtension coeff U)]
    (sigma : K ≃+* K) (a : H →* Kˣ)
    (htrace : ∀ h, sigma (U.character h)=(a h : K)*U.character h) :
    ∃ B : (Matrix (Fin r) (Fin r) K)ˣ, ∀ h,
      coefficient sigma (representationMatrixOver U h)=
        scalar (a h)*MulAut.conj B (representationMatrixOver U h) := by
  let Us := coordinateScalarExtension sigma.toRingHom U
  let Ua := WreathTensor.scalarTwist a U
  letI : IsIrreducible (coordinateScalarExtension coeff Us) :=
    coordinateScalarExtension_irreducible_twice coeff sigma.toRingHom U
  have hchars : (coordinateScalarExtension coeff Us).character=
      (coordinateScalarExtension coeff Ua).character := by
    funext h
    rw [coordinateScalarExtension_character coeff Us,
      coordinateScalarExtension_character coeff Ua]
    apply congrArg coeff
    change (coordinateScalarExtension sigma.toRingHom U).character h=
      LinearMap.trace K _ ((a h : K) • U h)
    rw [coordinateScalarExtension_character,map_smul]
    exact htrace h
  have hmatrix (h : H) : representationMatrixOver Ua h=
      scalar (a h)*representationMatrixOver U h := by
    apply Units.ext
    rw [Units.val_mul,representationMatrixOver_coe,representationMatrixOver_coe,scalar_coe]
    change LinearMap.toMatrixAlgEquiv' ((a h : K) • U h)=
      ((a h : K) • (1 : Matrix (Fin r) (Fin r) K))*LinearMap.toMatrixAlgEquiv' (U h)
    simp only [map_smul,smul_mul_assoc,one_mul]
  obtain ⟨B,hB⟩ := exists_normal_matrix_of_complex_character_eq coeff Us Ua hchars
  refine ⟨B,fun h => ?_⟩
  have hh := hB h
  rw [hmatrix,map_mul,conj_scalar] at hh
  simpa only [Us,representationMatrixOver_coefficient] using hh

/-- The scalar at the field generator determines a literal finite cyclic line. -/
def fieldLine {K : Type} [Field K] (f : ℕ) [NeZero f]
    (u : Kˣ) (hu : u^f=1) : Cf f →* Kˣ where
  toFun c := u^c.toAdd.val
  map_one' := by simp
  map_mul' c d := by
    change u^((c.toAdd+d.toAdd).val)=u^c.toAdd.val*u^d.toAdd.val
    rw [ZMod.val_add,←pow_eq_pow_mod _ hu,pow_add]

@[simp] theorem fieldLine_value {K : Type} [Field K] (f : ℕ) [NeZero f]
    (u : Kˣ) (hu : u^f=1) (c : Cf f) : fieldLine f u hu c=u^c.toAdd.val := rfl

variable {D K : Type} [Group D] [Finite D] [Field K]
  {r : ℕ} [Nonempty (Fin r)]
  (coeff : K →+* ℂ) (S : Subgroup D) [S.Normal]
  (R : Representation K D (Fin r → K))
  [IsIrreducible (coordinateScalarExtension coeff (R.comp S.subtype))]
  (phiS : MulAut S) (U : Representation K (Ambient phiS) (Fin r → K))
  [IsIrreducible (coordinateScalarExtension coeff U)]
  (hU : ∀ n : S, U (SemidirectProduct.inl n)=R (n : D))
  (sigma : K ≃+* K) (a : Ambient phiS →* Kˣ)
  (ha : ∀ n : S, a (SemidirectProduct.inl n)=1)
  (hR : ∀ d, sigma (R.character d)=R.character d)
  (htrace : ∀ x, sigma (U.character x)=(a x : K)*U.character x)
  (f : ℕ) [NeZero f] (hperiod : orderOf phiS ∣ f)
  (act : Cf f →* MulAut D)

include hperiod in
theorem return_scalar_period : a (generatorElement phiS)^f=1 := by
  obtain ⟨k,hk⟩ := hperiod
  rw [hk,pow_mul]
  have hgen : a (generatorElement phiS)^orderOf phiS=1 := by
    rw [←map_pow,CyclicRepresentationGeneratorR18.generator_power,map_one]
  rw [hgen,one_pow]

include coeff hU ha hR htrace hperiod in
/-- One matrix returns the same whole projective upper; its line is trivial on D. -/
theorem exists_same_projective_return :
    ∃ (nu : (D ⋊[act] Cf f) →* Kˣ) (A : (Matrix (Fin r) (Fin r) K)ˣ),
      (∀ d : D, nu (SemidirectProduct.inl d)=1) ∧
      (∀ x : D ⋊[act] Cf f, nu x=a (generatorElement phiS)^x.right.toAdd.val) ∧
      (∀ x : D ⋊[act] Cf f,
        coefficient sigma (upperMatrix f act (representationMatrixOver R)
          (representationMatrixOver U (generatorElement phiS)) x)=
        scalar (nu x)*MulAut.conj A (upperMatrix f act (representationMatrixOver R)
          (representationMatrixOver U (generatorElement phiS)) x)) := by
  letI : IsIrreducible ((coordinateScalarExtension coeff R).comp S.subtype) := by
    rw [←coordinateScalarExtension_domain_comp]
    infer_instance
  letI : IsIrreducible (coordinateScalarExtension coeff R) :=
    CyclicIrreducibleExtension.irreducible_of_restriction S _
  obtain ⟨A,hA⟩ := exists_normal_coefficient_matrix coeff R sigma hR
  obtain ⟨B,hB⟩ := exists_twisted_coefficient_matrix coeff U sigma a htrace
  have hnormal (n : S) : representationMatrixOver U (SemidirectProduct.inl n)=
      representationMatrixOver R (n : D) := by
    apply Units.ext
    exact congrArg LinearMap.toMatrixAlgEquiv' (hU n)
  have hcompare (n : S) :
      MulAut.conj A (representationMatrixOver (R.comp S.subtype) n)=
      MulAut.conj B (representationMatrixOver (R.comp S.subtype) n) := by
    rw [representationMatrixOver_comp]
    calc
      _ = coefficient sigma (representationMatrixOver R (n : D)) := (hA n).symm
      _ = coefficient sigma (representationMatrixOver U (SemidirectProduct.inl n)) := by rw [hnormal]
      _ = scalar (a (SemidirectProduct.inl n))*
          MulAut.conj B (representationMatrixOver U (SemidirectProduct.inl n)) := hB _
      _ = _ := by rw [ha,map_one,one_mul,hnormal]; rfl
  let T := representationMatrixOver U (generatorElement phiS)
  let u := a (generatorElement phiS)
  have hT : coefficient sigma T=scalar u*MulAut.conj A T := by
    have he := conjugations_eq_over_of_irreducible coeff (R.comp S.subtype) A B hcompare T
    exact (hB (generatorElement phiS)).trans (congrArg (fun z => scalar u*z) he.symm)
  have hu : u^f=1 := return_scalar_period S phiS a f hperiod
  let nu : (D ⋊[act] Cf f) →* Kˣ :=
    (fieldLine f u hu).comp SemidirectProduct.rightHom
  refine ⟨nu,A,?_,?_,?_⟩
  · intro d
    change u^(1 : Cf f).toAdd.val=1
    simp
  · intro x
    rfl
  · intro x
    change coefficient sigma (representationMatrixOver R x.left*T^x.right.toAdd.val)=
      scalar (u^x.right.toAdd.val)*MulAut.conj A (representationMatrixOver R x.left*T^x.right.toAdd.val)
    rw [map_mul,map_pow,hA,hT,(scalar_commute u (MulAut.conj A T)).mul_pow]
    simp only [map_mul,map_pow]
    rw [←mul_assoc,←((scalar_commute u
      (MulAut.conj A (representationMatrixOver R x.left))).pow_left x.right.toAdd.val).eq,mul_assoc]

#check exists_twisted_coefficient_matrix
#check fieldLine
#check fieldLine_value
#check return_scalar_period
#check exists_same_projective_return
end Feit.E7MixedUpperGaloisR49

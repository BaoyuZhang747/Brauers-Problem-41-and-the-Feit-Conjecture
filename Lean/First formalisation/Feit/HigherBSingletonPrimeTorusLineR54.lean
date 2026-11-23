import Feit.HigherBSingletonShortRootR54
import Feit.E7DiagonalPrimeLeviR44

/-! The singleton's literal prime quadratic torus, short-root subgroup and
third hyperbolic torus in one original ambient embedding. The spinor kernel
intersection and its prescribed CF(8p) line are constructed. No subgroup,
line, field equality or matched/source conclusion is an input. The actual
disjoint-support embedding and the published spinor/determinant dictionary
remain explicit original interpretation data. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonPrimeTorusLineR54
open Matrix CyclicComplexPairingR3
open HigherBSingletonShortRootR54 OddOrthogonalThirdTorusR34
open OddOrthogonalSpinorTorusR34
open scoped MatrixGroups

variable {F E k D : Type} [Field F] [Field E] [Algebra F E]
  [Field k] [Finite k] [Group D]
  (f : F →+* k) (basis : Module.Basis (Fin 2) F E)

def torusSL : Eˣ →* SL(3, k) :=
  (SpecialLinearGroup.map f).comp (E7DiagonalPrimeLeviR44.normCorrected basis)

theorem torusSL_injective : Function.Injective (torusSL f basis) := by
  intro x y h
  apply E7DiagonalPrimeLeviR44.normCorrected_injective basis
  apply Subtype.ext
  ext i j
  apply f.injective
  exact congrArg (fun g : SL(3, k) => (g : Matrix (Fin 3) (Fin 3) k) i j) h

private theorem corrected_matrix (x : Eˣ) :
    (E7DiagonalPrimeLeviR44.normCorrected basis x : Matrix (Fin 3) (Fin 3) F) =
      !![(FiniteFieldMatrixCarrier.regular basis x) 0 0,
          (FiniteFieldMatrixCarrier.regular basis x) 0 1, 0;
         (FiniteFieldMatrixCarrier.regular basis x) 1 0,
          (FiniteFieldMatrixCarrier.regular basis x) 1 1, 0;
         0, 0, ((GeneralLinearGroup.det (FiniteFieldMatrixCarrier.regular basis x))⁻¹ : Fˣ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Only this determinant-corrected two-by-one block centralizes T3. -/
theorem torusSL_commutes_third (x : Eˣ) (t : kˣ) :
    Commute (SpecialLinearGroup.toGL (torusSL f basis x)) (third t) := by
  change SpecialLinearGroup.toGL (torusSL f basis x) * third t =
    third t * SpecialLinearGroup.toGL (torusSL f basis x)
  apply Units.ext
  change ((E7DiagonalPrimeLeviR44.normCorrected basis x : Matrix (Fin 3) (Fin 3) F).map f) *
      (third t : Matrix (Fin 3) (Fin 3) k) =
    (third t : Matrix (Fin 3) (Fin 3) k) *
      ((E7DiagonalPrimeLeviR44.normCorrected basis x : Matrix (Fin 3) (Fin 3) F).map f)
  rw [corrected_matrix basis, third_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.map_apply, mul_comm]

def matrixProduct : Eˣ × kˣ →* GL (Fin 3) k where
  toFun x := SpecialLinearGroup.toGL (torusSL f basis x.1) * third x.2
  map_one' := by simp
  map_mul' x y := by
    change SpecialLinearGroup.toGL (torusSL f basis (x.1 * y.1)) * third (x.2 * y.2) =
      (SpecialLinearGroup.toGL (torusSL f basis x.1) * third x.2) *
        (SpecialLinearGroup.toGL (torusSL f basis y.1) * third y.2)
    simp only [map_mul]
    rw [mul_assoc, ← mul_assoc (SpecialLinearGroup.toGL (torusSL f basis y.1)),
      (torusSL_commutes_third f basis y.1 x.2).eq]
    simp only [mul_assoc]

theorem matrixProduct_injective : Function.Injective (matrixProduct f basis) := by
  apply (injective_iff_map_eq_one (matrixProduct f basis)).mpr
  intro x hx
  change SpecialLinearGroup.toGL (torusSL f basis x.1) * third x.2 = 1 at hx
  have hd := congrArg GeneralLinearGroup.det hx
  have hx2 : x.2 = 1 := by
    simpa only [map_mul, SpecialLinearGroup.coeToGL_det, third_det, one_mul, map_one] using hd
  have hx1 : x.1 = 1 := by
    apply torusSL_injective f basis
    apply SpecialLinearGroup.toGL_injective
    simpa only [hx2, map_one, mul_one] using hx
  exact Prod.ext hx1 hx2

abbrev Factors (d : Eˣ) :=
  Subgroup.zpowers d × Subgroup.zpowers (Multiplicative.ofAdd (1 : k))

def coordinates (d : Eˣ) : kˣ × Factors (k := k) d →*
    ((Eˣ × kˣ) × Multiplicative k) where
  toFun x := ((x.2.1.val, x.1), x.2.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordinates_injective (d : Eˣ) : Function.Injective (coordinates (k := k) d) := by
  intro x y h
  exact Prod.ext (congrArg (fun z => z.1.2) h)
    (Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
      (Subtype.ext (congrArg Prod.snd h)))

variable (iota : GL (Fin 3) k × (shortHom (F := k)).range →* D)

def fullMap (d : Eˣ) : kˣ × Factors (k := k) d →* D :=
  iota.comp (((matrixProduct f basis).prodMap (shortHom (F := k)).rangeRestrict).comp
    (coordinates d))

theorem fullMap_injective (hiota : Function.Injective iota) (d : Eˣ) :
    Function.Injective (fullMap f basis iota d) := by
  intro x y h
  apply coordinates_injective d
  have he := hiota h
  apply Prod.ext
  · exact matrixProduct_injective f basis (congrArg Prod.fst he)
  · apply short_injective
    exact congrArg (fun z => z.2.val) he

abbrev Squares := (powMonoidHom (α := kˣ) 2).range

def lowerMap (d : Eˣ) : Squares (k := k) × Factors (k := k) d →* D :=
  (fullMap f basis iota d).comp
    ((Squares (k := k)).subtype.prodMap (MonoidHom.id _))

theorem lowerMap_injective (hiota : Function.Injective iota) (d : Eˣ) :
    Function.Injective (lowerMap f basis iota d) := by
  intro x y h
  have he := fullMap_injective f basis iota hiota d h
  change (x.1.val, x.2) = (y.1.val, y.2) at he
  exact Prod.ext
    (Subtype.ext (congrArg (fun z : kˣ × Factors (k := k) d => z.1) he))
    (congrArg (fun z : kˣ × Factors (k := k) d => z.2) he)

variable (theta : D →* SquareClasses k)
  (hspin : ∀ g : GL (Fin 3) k, theta (iota (g, 1)) =
    QuotientGroup.mk' (Squares (k := k)) (GeneralLinearGroup.det g))

include hspin in
theorem fullMap_spinor (d : Eˣ) (p : ℕ) [CharP k p] (hodd : Odd p)
    (x : kˣ × Factors (k := k) d) :
    theta (fullMap f basis iota d x) = QuotientGroup.mk' (Squares (k := k)) x.1 := by
  have hu : theta (iota (1, (shortHom (F := k)).rangeRestrict x.2.2.val)) = 1 := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp x.2.2.property
    rw [← hz, map_zpow]
    change (theta.comp (iota.comp (MonoidHom.inr _ _)))
      (((shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k))) ^ z) = 1
    rw [map_zpow]
    have h := original_root_spinor (iota.comp (MonoidHom.inr _ _)) theta p hodd
    change (theta.comp (iota.comp (MonoidHom.inr _ _)))
      ((shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k))) = 1 at h
    rw [h, one_zpow]
  have he : fullMap f basis iota d x =
      iota (SpecialLinearGroup.toGL (torusSL f basis x.2.1.val), 1) *
        (iota (third x.1, 1) * iota (1, (shortHom (F := k)).rangeRestrict x.2.2.val)) := by
    rw [← map_mul, ← map_mul]
    apply congrArg iota
    change (SpecialLinearGroup.toGL (torusSL f basis x.2.1.val) * third x.1,
      (shortHom (F := k)).rangeRestrict x.2.2.val) = _
    ext <;> simp
  rw [he, map_mul, map_mul, hspin, hspin, SpecialLinearGroup.coeToGL_det,
    third_det, map_one, hu, one_mul, mul_one]

include hspin in
/-- The complete third torus is retained before taking the spinor kernel. -/
theorem original_kernel_intersection (d : Eˣ) (p : ℕ) [CharP k p] (hodd : Odd p) :
    (fullMap f basis iota d).range ⊓ theta.ker = (lowerMap f basis iota d).range := by
  apply le_antisymm
  · rintro y ⟨⟨x, rfl⟩, hx⟩
    change theta (fullMap f basis iota d x) = 1 at hx
    rw [fullMap_spinor f basis iota theta hspin d p hodd] at hx
    exact ⟨(⟨x.1, (QuotientGroup.eq_one_iff x.1).mp hx⟩, x.2), rfl⟩
  · rintro y ⟨x, rfl⟩
    refine ⟨⟨(x.1.val, x.2), rfl⟩, ?_⟩
    change theta (fullMap f basis iota d (x.1.val, x.2)) = 1
    rw [fullMap_spinor f basis iota theta hspin d p hodd]
    exact (QuotientGroup.eq_one_iff x.1.val).mpr x.1.property

/-- Primitive values on the same d and u(1), trivial on the full square torus. -/
theorem original_product_line (hiota : Function.Injective iota)
    (d : Eˣ) (hd : orderOf d = 8) (p : ℕ) [CharP k p]
    (hp : p.Prime) (hodd : Odd p) :
    ∃ e : (Squares (k := k) × Factors (k := k) d) ≃* (lowerMap f basis iota d).range,
      (∀ x, (e x : D) = lowerMap f basis iota d x) ∧
      ∃ beta : (lowerMap f basis iota d).range →* ℂˣ,
        (∀ t, beta (e (t, 1)) = 1) ∧
        beta (e (1, E7DiagonalPrimeLeviR44.generator d, 1)) = complexRoot 8 ∧
        beta (e (1, 1, E7DiagonalPrimeLeviR44.generator
          (Multiplicative.ofAdd (1 : k)))) = complexRoot p ∧
        characterField (fun x => (beta x : ℂ)) = cyclotomicField (8 * p) := by
  have hdg : orderOf (E7DiagonalPrimeLeviR44.generator d) = 8 :=
    (E7DiagonalPrimeLeviR44.generator_order d).trans hd
  have hug : orderOf (E7DiagonalPrimeLeviR44.generator
      (Multiplicative.ofAdd (1 : k))) = p :=
    (E7DiagonalPrimeLeviR44.generator_order _).trans
      (CharP.eq k (CharP.addOrderOf_one k) (inferInstance : CharP k p))
  have hcop : Nat.Coprime 8 p := by simpa using hodd.coprime_two_left.pow_left 3
  obtain ⟨beta0, ht, hdv, huv, hf⟩ := CyclicCarrierValueField.exists_product_line
    (1 : Squares (k := k) →* ℂˣ) (fun _ => Or.inl rfl)
    (E7DiagonalPrimeLeviR44.generator d) (E7DiagonalPrimeLeviR44.generator_spans d)
    (E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k)))
    (E7DiagonalPrimeLeviR44.generator_spans _)
    (by decide : 0 < 8) hp.pos hcop (complexRoot 8) (complexRoot p)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 8 (by decide)))
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive p hp.ne_zero)) hdg hug
  let e := MonoidHom.ofInjective (lowerMap_injective f basis iota hiota d)
  refine ⟨e, (fun _ => rfl), CyclicCarrierValueField.transport e beta0, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (CyclicCarrierValueField.transport_apply e beta0 (t, 1)).trans (ht t)
  · exact (CyclicCarrierValueField.transport_apply e beta0 _).trans hdv
  · exact (CyclicCarrierValueField.transport_apply e beta0 _).trans huv
  · exact (CyclicCarrierValueField.transport_field e beta0).trans hf

end Feit.HigherBSingletonPrimeTorusLineR54

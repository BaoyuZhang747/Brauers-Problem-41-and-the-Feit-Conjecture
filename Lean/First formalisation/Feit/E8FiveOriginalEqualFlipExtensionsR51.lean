import Feit.RationalConstituentResponseExtensionsR19
import Feit.TensorPairComponentActionR19
import Feit.MatrixTensorCorrectionUnitR13
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The actual equal-label tensor flip for the original unitary order-five
series. The factor algebra is arbitrary with its given rational splitting;
in particular no type-A4 algebra is substituted for the B2 or A1 cases.
The full commutant chooses the component and copy of the GIVEN constituent.
On an equal pair the literal rational swap unit supplies innerness and its
square-one relation. One extension is chosen before every coefficient response.
The original source must identify the chosen equal HC label. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E8FiveOriginalEqualFlipExtensionsR51
open TensorProduct Representation RationalHeckeCornerR2 MatrixComponentRangeR14
open SourceHeckeCornerR2 CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K A G V : Type*} [Field K] [CharZero K] [Ring A] [Algebra ℚ A]
  [Group G] [AddCommGroup V] [Module K V]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)

local notation "pn" => (fun k : ι × ι => n (Prod.fst k) × n (Prod.snd k))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA

def matrixEmbedding (i : ι) :
    Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n i) (n i) ℚ →ₐ[ℚ]
      Matrix (n i × n i) (n i × n i) K :=
  ((algebraMap ℚ K).mapMatrix).toRatAlgHom.comp
    (SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)).toAlgHom

def flipUnit (i : ι) : (Matrix (n i × n i) (n i × n i) K)ˣ :=
  Units.map (matrixEmbedding n i (K := K)).toMonoidHom
    (MatrixTensorCorrectionUnitR13.swapUnit ℚ (n i))

theorem flipUnit_rational (i : ι) :
    (flipUnit n i (K := K)).val =
      (SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
        (MatrixTensorCorrectionUnitR13.swapUnit ℚ (n i)).val).map (algebraMap ℚ K) := rfl

theorem flipUnit_sq (i : ι) : flipUnit n i (K := K) ^ 2 = 1 := by
  unfold flipUnit
  rw [← map_pow, MatrixTensorCorrectionUnitR13.swapUnit_sq, map_one]

theorem flipUnit_period (i : ι) (m : ℕ) (hm : 2 ∣ m) :
    flipUnit n i (K := K) ^ m = 1 := by
  obtain ⟨a, rfl⟩ := hm
  rw [pow_mul, flipUnit_sq, one_pow]

variable (rho : Representation K G V)
  (alpha : K ⊗[ℚ] (A ⊗[ℚ] A) ≃ₐ[K] IntertwiningMap rho rho)
local notation "Phi" => matrixDecomposition pn ET rho alpha

theorem equal_component_innerness (D : (Module.End K V)ˣ)
    (hact : ∀ a b : A,
      D.val * (image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
        (image rho alpha (b ⊗ₜ[ℚ] a)).toLinearMap)
    (i : ι) (M : Matrix (n i × n i) (n i × n i) K) :
    D.val * (component pn rho Phi (i,i) M).toLinearMap * D.inv =
      (component pn rho Phi (i,i)
        ((flipUnit n i).val * M * (flipUnit n i).inv)).toLinearMap := by
  let op : Matrix (n i × n i) (n i × n i) K →ₗ[K] Module.End K V :=
    (IntertwiningMap.toLinearMapl rho rho).comp
      ((Phi).toLinearMap.comp
        (LinearMap.single K (fun k : ι × ι => Matrix (pn k) (pn k) K) (i,i)))
  let B := flipUnit n i (K := K)
  let L : Matrix (n i × n i) (n i × n i) K →ₗ[K] Module.End K V :=
    { toFun := fun N => D.val * op N * D.inv
      map_add' := by intro N P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a N
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  let F : Matrix (n i × n i) (n i × n i) K →ₗ[K] Module.End K V :=
    { toFun := fun N => op (B.val * N * B.inv)
      map_add' := by intro N P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a N
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have hUnitInv : (1 : Aˣ).inv = 1 := rfl
  have htwist : ∀ a b : A,
      D.val * (image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
        (image rho alpha (b ⊗ₜ[ℚ] ((1 : Aˣ).val * a * (1 : Aˣ).inv))).toLinearMap := by
    intro a b
    simpa only [Units.val_one, hUnitInv, one_mul, mul_one] using hact a b
  have ht (z : Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n i) (n i) ℚ) :
      L (matrixEmbedding n i z) = F (matrixEmbedding n i z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      have hb : B.val * matrixEmbedding n i (x ⊗ₜ[ℚ] y) * B.inv =
          matrixEmbedding n i (y ⊗ₜ[ℚ] x) := by
        change matrixEmbedding n i (MatrixTensorCorrectionUnitR13.swapUnit ℚ (n i)).val *
          matrixEmbedding n i (x ⊗ₜ[ℚ] y) *
          matrixEmbedding n i (MatrixTensorCorrectionUnitR13.swapUnit ℚ (n i)).inv = _
        rw [← map_mul, ← map_mul]
        exact congrArg (matrixEmbedding n i)
          (MatrixTensorCorrectionUnitR13.swapUnit_conjugate ℚ (n i) x y)
      change D.val * op (matrixEmbedding n i (x ⊗ₜ[ℚ] y)) * D.inv =
        op (B.val * matrixEmbedding n i (x ⊗ₜ[ℚ] y) * B.inv)
      rw [hb]
      change D.val * (component pn rho Phi (i,i)
        ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i) (x ⊗ₜ[ℚ] y)).map
          (algebraMap ℚ K))).toLinearMap * D.inv =
        (component pn rho Phi (i,i)
          ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i) (y ⊗ₜ[ℚ] x)).map
            (algebraMap ℚ K))).toLinearMap
      simpa only [Units.val_one, hUnitInv, map_one, Pi.one_apply, one_mul, mul_one] using
        TensorPairComponentActionR19.diagonal_component_action n eA rho alpha D
          (1 : Aˣ) htwist i x y
    | add z w hz hw => simp only [map_add, hz, hw]
  have hq (N : Matrix (n i × n i) (n i × n i) ℚ) :
      L (N.map (algebraMap ℚ K)) = F (N.map (algebraMap ℚ K)) := by
    have h := ht ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)).symm N)
    change L ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
      ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)).symm N)).map (algebraMap ℚ K)) =
      F ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
      ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)).symm N)).map (algebraMap ℚ K)) at h
    simpa only [AlgEquiv.apply_symm_apply] using h
  obtain ⟨z,rfl⟩ :=
    (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n i)).surjective M
  change L (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n i) z) =
    F (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n i) z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a N =>
    rw [RationalMatrixBaseChangeR2.matrixScalarEquiv_tmul, map_smul, map_smul, hq]
  | add z w hz hw => simp only [map_add, hz, hw]

variable [Finite G] (phi : MulAut G) (E : Representation K (Ambient phi) V)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = rho g)
local notation "D" => Representation.asGroupHom E (generatorElement phi)

local instance (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

variable (Response : (K ≃+* K) → Type*)
  (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
  (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
  (Allowed : (K ≃+* K) → Prop)
  (hresponse : ∀ sigma, Allowed sigma →
    ∃ response, RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma (S sigma response))
  (hreturnE : ∀ sigma response a x, S sigma response (E a x) =
    (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • E a (S sigma response x))

include hrest hresponse hreturnE in
theorem original_equal_flip_extensions
    (hact : ∀ a b : A,
      (D).val * (image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * (D).inv =
        (image rho alpha (b ⊗ₜ[ℚ] a)).toLinearMap)
    (heven : 2 ∣ orderOf phi) (j0 : ∀ k, pn k)
    {W : Type*} [AddCommGroup W] [Module K W]
    (tau : Representation K G W) [IsIrreducible tau]
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ k, ∃ t : Representation.Equiv tau
        (rationalImage pn ET rho alpha k (j0 k)).range.toRepresentation,
      k.1 = k.2 →
      ∃ B : (Matrix (pn k) (pn k) K)ˣ,
        ∃ b : Matrix (pn k) (pn k) ℚ,
          B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
          ∃ R : Representation K (Ambient phi) W,
            IsIrreducible R ∧
            (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
            (∀ x, (t (R (generatorElement phi) x) : V) =
              (D).val (component pn rho Phi k B.inv (t x : V))) ∧
            ∀ sigma, Allowed sigma →
              ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma (S sigma response) ∧
                (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                ∀ a x, U (R a x) =
                  (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • R a (U x) := by
  obtain ⟨⟨i,j⟩,t,hconst⟩ := RationalConstituentResponseExtensionsR19.all_constituents
    (A := A ⊗[ℚ] A) (K := K) pn ET rho alpha phi E hrest tau
    Response S nu Allowed hresponse hreturnE j0 f hf
  refine ⟨(i,j),t,?_⟩
  intro hij
  change i=j at hij
  subst j
  let B := flipUnit n i (K := K)
  let b := SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
    (MatrixTensorCorrectionUnitR13.swapUnit ℚ (n i)).val
  have hb : B.val=b.map (algebraMap ℚ K) := flipUnit_rational n i
  have hB2 : B^2=1 := flipUnit_sq n i
  have hperiod : B^orderOf phi=1 := flipUnit_period n i (orderOf phi) heven
  have hinner : ∀ N : Matrix (pn (i,i)) (pn (i,i)) K,
      (D).val.comp ((component pn rho Phi (i,i) N).toLinearMap.comp (D).inv) =
        (component pn rho Phi (i,i) (B.val*N*B.inv)).toLinearMap := by
    intro N
    exact equal_component_innerness n eA rho alpha (D) hact i N
  obtain ⟨R,hRirr,hRrest,hgen,hreturns⟩ := hconst B hinner hperiod
  exact ⟨B,b,hb,hB2,R,hRirr,hRrest,hgen,hreturns b hb⟩

end Feit.E8FiveOriginalEqualFlipExtensionsR51

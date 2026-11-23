import Feit.UnitRootInjectiveExtensionR7
import Feit.GeneralLinearWeightCentralizerR6

/-! A universal determinant-one normalizer test detects the full GL block
normalizer. Scalar saturation uses an injective monic root extension, so
the proof applies to all coefficient rings, including nonreduced ones. -/

noncomputable section
namespace Feit.ScalarSaturationNormalizerR7
open Matrix GeneralLinearWeightCentralizerR6 UnitRootInjectiveExtensionR7
universe u v
variable (I : Type v) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type u) [CommRing A]

theorem scalar_mem (z : Aˣ) : GeneralLinearGroup.scalar I z∈centralizer I w A := by
  apply (mem_centralizer I w A _).mpr
  intro i j hij
  have hne : i≠j := fun h => hij (congrArg w h)
  change (Matrix.diagonal (fun _ => (z:A))) i j=0
  simp only [Matrix.diagonal_apply,if_neg hne]

theorem scalar_mul_mem_iff (z : Aˣ) (x : GeneralLinearGroup I A) :
    GeneralLinearGroup.scalar I z*x∈centralizer I w A ↔ x∈centralizer I w A := by
  constructor
  · intro h
    have h' := (centralizer I w A).mul_mem ((centralizer I w A).inv_mem (scalar_mem I w A z)) h
    simpa only [inv_mul_cancel_left] using h'
  · exact fun h => (centralizer I w A).mul_mem (scalar_mem I w A z) h

theorem map_mem_iff {B : Type*} [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (x : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f x∈centralizer I w B ↔ x∈centralizer I w A := by
  rw [mem_centralizer,mem_centralizer]
  constructor
  · intro h i j hij
    apply hf
    simpa only [GeneralLinearGroup.map_apply,map_zero] using h i j hij
  · intro h i j hij
    simpa only [GeneralLinearGroup.map_apply,h i j hij,map_zero]

theorem conjugate_scalar (g x : GeneralLinearGroup I A) (z : Aˣ) :
    g*(GeneralLinearGroup.scalar I z*x)*g⁻¹=
      GeneralLinearGroup.scalar I z*(g*x*g⁻¹) := by
  calc
    _=(g*GeneralLinearGroup.scalar I z)*x*g⁻¹ := by simp only [mul_assoc]
    _=(GeneralLinearGroup.scalar I z*g)*x*g⁻¹ := by rw [GeneralLinearGroup.scalar_commute]
    _=_ := by simp only [mul_assoc]

theorem normalizer_of_det_one [Nontrivial A] (hn : 0<Fintype.card I)
    (g : GeneralLinearGroup I A)
    (h : ∀ (B : Type u) [CommRing B] (f : A →+* B) (y : GeneralLinearGroup I B),
      GeneralLinearGroup.det y=1 →
      (y∈centralizer I w B ↔
        GeneralLinearGroup.map f g*y*(GeneralLinearGroup.map f g)⁻¹∈centralizer I w B))
    (x : GeneralLinearGroup I A) :
    x∈centralizer I w A ↔g*x*g⁻¹∈centralizer I w A := by
  let B := Extension A (Fintype.card I) (GeneralLinearGroup.det x)
  let f : A →+* B := embed A (Fintype.card I) (GeneralLinearGroup.det x)
  let z : Bˣ := rootUnit A (Fintype.card I) (GeneralLinearGroup.det x) hn
  let X := GeneralLinearGroup.map f x
  let G := GeneralLinearGroup.map f g
  have hf : Function.Injective f := embed_injective A _ _ hn
  have hz : z^(Fintype.card I)=Units.map f.toMonoidHom (GeneralLinearGroup.det x) :=
    rootUnit_pow A _ _ hn
  have hd : GeneralLinearGroup.det (GeneralLinearGroup.scalar I z⁻¹*X)=1 := by
    simp only [map_mul,GeneralLinearGroup.det_scalar,inv_pow,hz,X,GeneralLinearGroup.map_det]
    exact inv_mul_cancel _
  calc
    x∈centralizer I w A ↔X∈centralizer I w B := (map_mem_iff I w A f hf x).symm
    _ ↔GeneralLinearGroup.scalar I z⁻¹*X∈centralizer I w B :=
      (scalar_mul_mem_iff I w B z⁻¹ X).symm
    _ ↔G*(GeneralLinearGroup.scalar I z⁻¹*X)*G⁻¹∈centralizer I w B := h B f _ hd
    _ ↔GeneralLinearGroup.scalar I z⁻¹*(G*X*G⁻¹)∈centralizer I w B := by
      rw [conjugate_scalar]
    _ ↔G*X*G⁻¹∈centralizer I w B := scalar_mul_mem_iff I w B z⁻¹ _
    _ ↔g*x*g⁻¹∈centralizer I w A := by
      simpa only [map_mul,map_inv] using map_mem_iff I w A f hf (g*x*g⁻¹)

end Feit.ScalarSaturationNormalizerR7

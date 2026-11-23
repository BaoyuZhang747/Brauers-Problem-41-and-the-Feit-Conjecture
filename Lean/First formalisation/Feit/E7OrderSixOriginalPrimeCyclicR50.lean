import Feit.E7OrderSixOriginalPrimeIndexR50
import Feit.E7DiagonalPrimeLeviR44
import Feit.E7MixedOriginalCentralSeparationR49

/-! The faithful nine use the literal prime SL3 on nodes1,3. Multiplication
on the quadratic prime field, with inverse determinant correction, supplies
the element of order b. The existing sixth-coordinate separation applies to
the full original SL3 image and therefore to this same chosen cyclic group.
No selected cyclic element, desired order, or lower/torus disjointness is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalPrimeCyclicR50
open Matrix E7DiagonalPrimeLeviR44

variable {F E H C R X : Type} [Field F] [Field E] [Algebra F E]
  [Group H] [CommGroup C] [Group R] [Group X]
  (iota : SpecialLinearGroup (Fin 3) F →* H)

def primeMap (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Subgroup.zpowers d →* H :=
  (iota.comp (normCorrected basis)).comp (Subgroup.zpowers d).subtype

theorem primeMap_apply (basis : Module.Basis (Fin 2) F E) (d : Eˣ)
    (x : Subgroup.zpowers d) :
    primeMap iota basis d x=iota (normCorrected basis (x : Eˣ)) := rfl

theorem primeMap_injective (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Function.Injective (primeMap iota basis d) :=
  hiota.comp ((normCorrected_injective basis).comp Subtype.val_injective)

theorem primeMap_generator (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    primeMap iota basis d (FiniteFieldNormLine.generator E d)=
      iota (normCorrected basis d) := rfl

theorem original_prime_element_order (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    orderOf (primeMap iota basis d (FiniteFieldNormLine.generator E d))=orderOf d :=
  (orderOf_injective (primeMap iota basis d) (primeMap_injective iota hiota basis d)
    (FiniteFieldNormLine.generator E d)).trans (E7DiagonalPrimeLeviR44.generator_order d)

theorem primeMap_range_le (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    (primeMap iota basis d).range ≤ iota.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨normCorrected basis (x : Eˣ),rfl⟩

theorem original_prime_field_fixed (basis : Module.Basis (Fin 2) F E) (d : Eˣ)
    (phi : MulAut H) (hprime : ∀ a, phi (iota a)=iota a)
    (x : Subgroup.zpowers d) :
    phi (primeMap iota basis d x)=primeMap iota basis d x :=
  hprime _

theorem original_prime_normal (basis : Module.Basis (Fin 2) F E) (d : Eˣ)
    (pi : H →* C) (hSL3Kernel : iota.range ≤ pi.ker) (x : Subgroup.zpowers d) :
    pi (primeMap iota basis d x)=1 :=
  hSL3Kernel ⟨normCorrected basis (x : Eˣ),rfl⟩

/- The centre witness belongs to the geometric E6. In particular it is
not required to be rational when p is5 modulo12 and the field exponent is odd. -/
variable (embed : H →* X) (hembed : Function.Injective embed)
  (A : Subgroup X) (hA : (embed.comp iota).range ≤ A)
  (tau : C × C →* H)
  (hcentral : ∀ a : A, ∀ t : (embed.comp tau).range, Commute (a : X) (t : X))

include hembed hA hcentral in
theorem original_prime_torus_commute (basis : Module.Basis (Fin 2) F E) (d : Eˣ)
    (x : Subgroup.zpowers d) (c : C × C) :
    Commute (primeMap iota basis d x) (tau c) := by
  change primeMap iota basis d x*tau c=tau c*primeMap iota basis d x
  apply hembed
  simp only [map_mul]
  exact (hcentral ⟨embed (primeMap iota basis d x),
    hA ⟨normCorrected basis (x : Eˣ),rfl⟩⟩ ⟨embed (tau c),⟨c,rfl⟩⟩).eq

variable (T : Subgroup A) (z : T) (sixth : T →* R)
  (horder : orderOf (sixth z)=3)
  (hcenter : ∀ x : A, x∈Subgroup.center A → ∃ n : Fin 3, x=z.val^n.val)
  (hsmall : ∀ x : T, x.val∈(embed.comp iota).range.subgroupOf A → sixth x=1)

include hembed hA hcentral horder hcenter hsmall in
theorem original_full_SL3_disjoint : Disjoint iota.range tau.range := by
  have hd0 := E7MixedOriginalCentralSeparationR49.original_torus_disjoint
    T ((embed.comp iota).range.subgroupOf A) z sixth horder hcenter hsmall
    A.subtype Subtype.val_injective (embed.comp tau).range
    (fun t a => (hcentral a t).symm)
  have hd : Disjoint (embed.comp iota).range (embed.comp tau).range := by
    simpa only [Subgroup.map_subgroupOf_eq_of_le hA] using hd0
  apply Subgroup.disjoint_def.mpr
  intro x hx ht
  obtain ⟨a,ha⟩ := hx
  obtain ⟨c,hc⟩ := ht
  apply hembed
  rw [map_one]
  exact Subgroup.disjoint_def.mp hd ⟨a,congrArg embed ha⟩ ⟨c,congrArg embed hc⟩

include hembed hA hcentral horder hcenter hsmall in
theorem original_prime_torus_disjoint (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Disjoint (primeMap iota basis d).range tau.range :=
  (original_full_SL3_disjoint iota embed hembed A hA tau hcentral
    T z sixth horder hcenter hsmall).mono_left (primeMap_range_le iota basis d)

include hembed hA hcentral horder hcenter hsmall in
/-- The same original prime-field element and all lower-product inputs are
constructed together. The scalar-character choice remains in the actual
faithful-nine caller and uses this same generator. -/
theorem exists_original_prime_cyclic [Finite F] [Finite E]
    (hiota : Function.Injective iota)
    (p r : ℕ) (hp : p.Prime)
    (hF : Nat.card F=p) (hE : Nat.card E=p^2)
    (hr : r=(p-1).factorization 2) (hres : p%12=5 ∨ p%12=7)
    (phi : MulAut H) (hprime : ∀ a, phi (iota a)=iota a)
    (pi : H →* C) (hSL3Kernel : iota.range ≤ pi.ker) :
    let basis := FiniteFieldMatrixCarrier.quadraticBasis p hp hF hE
    ∃ d : Eˣ, orderOf d=Nat.lcm 12 (2^(r+1)) ∧
      Function.Injective (primeMap iota basis d) ∧
      orderOf (FiniteFieldNormLine.generator E d)=Nat.lcm 12 (2^(r+1)) ∧
      (∀ x : Subgroup.zpowers d,
        x∈Subgroup.zpowers (FiniteFieldNormLine.generator E d)) ∧
      (∀ x, phi (primeMap iota basis d x)=primeMap iota basis d x) ∧
      (∀ x, pi (primeMap iota basis d x)=1) ∧
      (∀ x c, Commute (primeMap iota basis d x) (tau c)) ∧
      Disjoint (primeMap iota basis d).range tau.range := by
  intro basis
  obtain ⟨d,hd⟩ := FiniteFieldNormLine.exists_unit_order E
    (show Nat.lcm 12 (2^(r+1))∣Nat.card E-1 by
      rw [hE]
      exact E7OrderSixOriginalPrimeIndexR50.original_prime_order_dvd p r hr hres)
  refine ⟨d,hd,primeMap_injective iota hiota basis d,
    (FiniteFieldNormLine.generator_order E d).trans hd,
    FiniteFieldNormLine.generator_generates E d,
    original_prime_field_fixed iota basis d phi hprime,
    original_prime_normal iota basis d pi hSL3Kernel,
    original_prime_torus_commute iota embed hembed A hA tau hcentral basis d,
    original_prime_torus_disjoint iota embed hembed A hA tau hcentral T z sixth horder hcenter hsmall basis d⟩

set_option pp.maxSteps 20000 in
#check primeMap
#check primeMap_injective
#check original_prime_element_order
#check original_prime_field_fixed
#check original_prime_normal
#check original_prime_torus_commute
#check original_full_SL3_disjoint
#check original_prime_torus_disjoint
#check exists_original_prime_cyclic
end Feit.E7OrderSixOriginalPrimeCyclicR50

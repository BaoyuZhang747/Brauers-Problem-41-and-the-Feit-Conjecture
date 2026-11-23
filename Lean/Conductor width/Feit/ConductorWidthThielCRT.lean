import Feit.ConductorWidthThielLocalSigns

/-! The literal two-torsion of the unit group of a product of distinct
odd prime powers is exactly the independent coordinate sign group. -/

noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel
open Monomial

def twoTorsionCongr {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) :
    twoTorsion A ≃* twoTorsion B where
  toFun a := ⟨e a.val, by change (e a.val) ^ 2 = 1; rw [← map_pow, a.property, map_one]⟩
  invFun b := ⟨e.symm b.val, by change (e.symm b.val) ^ 2 = 1; rw [← map_pow, b.property, map_one]⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_mul' a b := Subtype.ext (e.map_mul a.val b.val)

def twoTorsionPi {I : Type*} (A : I → Type*) [∀ i, CommGroup (A i)] :
    twoTorsion (∀ i, A i) ≃* (∀ i, twoTorsion (A i)) where
  toFun a i := ⟨a.val i, congrFun a.property i⟩
  invFun a := ⟨fun i => (a i).val, funext fun i => (a i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {I : Type*} [Fintype I] (n : I → ℕ)
    (hcop : Pairwise (Nat.Coprime on n))
    (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i))

def inversionCRT : twoTorsion (ZMod (∏ i, n i))ˣ ≃* (∀ i : I, QuadraticSigns) :=
  ((twoTorsionCongr (unitCRT n hcop)).trans
    (twoTorsionPi (fun i => (ZMod (n i))ˣ))).trans
      (MulEquiv.piCongrRight (fun i => localSignEquiv (hpp i) (hodd i)))

def coordinateSign (i : I) : twoTorsion (ZMod (∏ j, n j))ˣ →* QuadraticSigns where
  toFun a := inversionCRT n hcop hpp hodd a i
  map_one' := congrFun (map_one (inversionCRT n hcop hpp hodd)) i
  map_mul' a b := congrFun (map_mul (inversionCRT n hcop hpp hodd) a b) i

theorem coordinateSign_eq_one_iff (i : I) (a : twoTorsion (ZMod (∏ j, n j))ˣ) :
    coordinateSign n hcop hpp hodd i a = 1 ↔
      reduceUnit (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) a.val = 1 := by
  change localSign (hpp i) (hodd i) ⟨unitCRT n hcop a.val i, _⟩ = 1 ↔ _
  rw [localSign_eq_one_iff]
  change unitCRT n hcop a.val i = 1 ↔ _
  rw [unitCRT_apply]

theorem coordinateSign_complex (i : I) (a : twoTorsion (ZMod (∏ j, n j))ˣ) :
    ((coordinateSign n hcop hpp hodd i a : ℂˣ) : ℂ) =
      if reduceUnit (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) a.val = 1
      then 1 else -1 := by
  change ((if unitCRT n hcop a.val i = 1 then (1 : QuadraticSigns) else negativeSign).val : ℂ) = _
  rw [unitCRT_apply]
  split_ifs <;> rfl

theorem coordinateSign_surjective (i : I) :
    Function.Surjective (coordinateSign n hcop hpp hodd i) := by
  intro z
  classical
  refine ⟨(inversionCRT n hcop hpp hodd).symm (Function.update 1 i z), ?_⟩
  change inversionCRT n hcop hpp hodd
    ((inversionCRT n hcop hpp hodd).symm (Function.update 1 i z)) i = z
  rw [MulEquiv.apply_symm_apply]
  simp

def coordinateInvolution (i : I) : twoTorsion (ZMod (∏ j, n j))ˣ :=
  (inversionCRT n hcop hpp hodd).symm (Function.update 1 i negativeSign)

theorem coordinateInvolution_sign (i j : I) :
    coordinateSign n hcop hpp hodd j (coordinateInvolution n hcop hpp hodd i) =
      if j = i then negativeSign else 1 := by
  change inversionCRT n hcop hpp hodd
    ((inversionCRT n hcop hpp hodd).symm (Function.update 1 i negativeSign)) j = _
  rw [MulEquiv.apply_symm_apply]
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji, hji]

include hcop hpp hodd in
theorem inversionCRT_card : Nat.card (twoTorsion (ZMod (∏ i, n i))ˣ) =
    Nat.card (∀ i : I, QuadraticSigns) := Nat.card_congr (inversionCRT n hcop hpp hodd).toEquiv

end Feit.ConductorWidth.Thiel

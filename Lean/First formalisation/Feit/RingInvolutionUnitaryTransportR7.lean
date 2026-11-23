import Feit.SplitSpecialUnitaryProductRingR7

/-! Actual unitary Gram groups transport along coefficient ring equivalences
intertwining the specified coefficient automorphisms. All matrix inclusions,
determinants and compatible ring-map squares are retained. The final split
equivalences specialize to literal swap on B × B; this file does not assume
or assert any quadratic tensor splitting. -/

noncomputable section
namespace Feit.RingInvolutionUnitaryTransportR7
open Matrix
open GeneralLinearCorrectedGraphR6 (inverseTranspose)

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (A : Type*) [CommRing A] (σ : A ≃+* A)

def frobenius : MulAut (GeneralLinearGroup I A) :=
  (Units.mapEquiv σ.mapMatrix.toMulEquiv).trans (inverseTranspose I A)

def dagger (M : Matrix I I A) : Matrix I I A := (M.map σ).transpose

def unitary : Subgroup (GeneralLinearGroup I A) :=
  LangFixedTransporterR3.fixedSubgroup (frobenius I A σ)

theorem mem_unitary_iff_gram (g : GeneralLinearGroup I A) :
    g ∈ unitary I A σ ↔ dagger I A σ g.val*g.val=1 := by
  change frobenius I A σ g=g ↔ _
  have hv : ((frobenius I A σ g)⁻¹*g).val=dagger I A σ g.val*g.val := rfl
  constructor
  · intro h
    rw [← hv,h,inv_mul_cancel]
    rfl
  · intro h
    exact inv_mul_eq_one.mp (Units.ext (hv.trans h))

def special : Subgroup (unitary I A σ) :=
  (GeneralLinearGroup.det.comp (unitary I A σ).subtype).ker

variable (B : Type*) [CommRing B] (τ : B ≃+* B)

theorem map_frobenius (f : A →+* B) (hf : ∀a,f (σ a)=τ (f a))
    (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f (frobenius I A σ g)=
      frobenius I B τ (GeneralLinearGroup.map f g) := by
  apply Units.ext
  ext i j
  exact hf (g.inv j i)

def map (f : A →+* B) (hf : ∀a,f (σ a)=τ (f a)) :
    unitary I A σ →* unitary I B τ where
  toFun g := ⟨GeneralLinearGroup.map f g.val,by
    change frobenius I B τ (GeneralLinearGroup.map f g.val)=GeneralLinearGroup.map f g.val
    have hg : frobenius I A σ g.val=g.val := g.property
    rw [← map_frobenius I A σ B τ f hf,hg]⟩
  map_one' := Subtype.ext (map_one (GeneralLinearGroup.map f))
  map_mul' g h := Subtype.ext (map_mul (GeneralLinearGroup.map f) g.val h.val)

theorem map_toGL (f : A →+* B) (hf : ∀a,f (σ a)=τ (f a)) (g : unitary I A σ) :
    (map I A σ B τ f hf g).val=GeneralLinearGroup.map f g.val := rfl

theorem map_det (f : A →+* B) (hf : ∀a,f (σ a)=τ (f a)) (g : unitary I A σ) :
    GeneralLinearGroup.det (map I A σ B τ f hf g).val=
      Units.map f.toMonoidHom (GeneralLinearGroup.det g.val) :=
  GeneralLinearGroup.map_det f g.val

def specialMap (f : A →+* B) (hf : ∀a,f (σ a)=τ (f a)) :
    special I A σ →* special I B τ where
  toFun g := ⟨map I A σ B τ f hf g.val,by
    change GeneralLinearGroup.det (GeneralLinearGroup.map f g.val.val)=1
    have hg : GeneralLinearGroup.det g.val.val=1 := g.property
    rw [GeneralLinearGroup.map_det,hg,map_one]⟩
  map_one' := Subtype.ext (map_one (map I A σ B τ f hf))
  map_mul' g h := Subtype.ext (map_mul (map I A σ B τ f hf) g.val h.val)

theorem specialMap_inclusion (f : A →+* B) (hf : ∀a,f (σ a)=τ (f a))
    (g : special I A σ) :
    (specialMap I A σ B τ f hf g).val.val=GeneralLinearGroup.map f g.val.val := rfl

variable (e : A ≃+* B) (he : ∀a,e (σ a)=τ (e a))

include he in
theorem symm_intertwines (b : B) : e.symm (τ b)=σ (e.symm b) := by
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]

def equiv : unitary I A σ ≃* unitary I B τ where
  toFun := map I A σ B τ e.toRingHom he
  invFun := map I B τ A σ e.symm.toRingHom (symm_intertwines A σ B τ e he)
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact e.symm_apply_apply (g.val.val i j)
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact e.apply_symm_apply (g.val.val i j)
  map_mul' := map_mul (map I A σ B τ e.toRingHom he)

theorem equiv_toGL (g : unitary I A σ) :
    (equiv I A σ B τ e he g).val=GeneralLinearGroup.map e.toRingHom g.val := rfl

theorem equiv_entry (g : unitary I A σ) (i j : I) :
    (equiv I A σ B τ e he g).val.val i j=e (g.val.val i j) := rfl

theorem equiv_det (g : unitary I A σ) :
    GeneralLinearGroup.det (equiv I A σ B τ e he g).val=
      Units.map e.toMonoidHom (GeneralLinearGroup.det g.val) :=
  GeneralLinearGroup.map_det e.toRingHom g.val

def specialEquiv : special I A σ ≃* special I B τ where
  toFun := specialMap I A σ B τ e.toRingHom he
  invFun := specialMap I B τ A σ e.symm.toRingHom (symm_intertwines A σ B τ e he)
  left_inv g := by
    apply Subtype.ext
    exact (equiv I A σ B τ e he).symm_apply_apply g.val
  right_inv g := by
    apply Subtype.ext
    exact (equiv I A σ B τ e he).apply_symm_apply g.val
  map_mul' := map_mul (specialMap I A σ B τ e.toRingHom he)

theorem specialEquiv_toGL (g : special I A σ) :
    (specialEquiv I A σ B τ e he g).val.val=
      GeneralLinearGroup.map e.toRingHom g.val.val := rfl

theorem equiv_natural (C D : Type*) [CommRing C] [CommRing D]
    (σ' : C ≃+* C) (τ' : D ≃+* D) (e' : C ≃+* D)
    (he' : ∀c,e' (σ' c)=τ' (e' c))
    (f : A →+* C) (hf : ∀a,f (σ a)=σ' (f a))
    (h : B →+* D) (hh : ∀b,h (τ b)=τ' (h b))
    (hsquare : ∀a,e' (f a)=h (e a)) (g : unitary I A σ) :
    equiv I C σ' D τ' e' he' (map I A σ C σ' f hf g)=
      map I B τ D τ' h hh (equiv I A σ B τ e he g) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact hsquare (g.val.val i j)

theorem specialEquiv_natural (C D : Type*) [CommRing C] [CommRing D]
    (σ' : C ≃+* C) (τ' : D ≃+* D) (e' : C ≃+* D)
    (he' : ∀c,e' (σ' c)=τ' (e' c))
    (f : A →+* C) (hf : ∀a,f (σ a)=σ' (f a))
    (h : B →+* D) (hh : ∀b,h (τ b)=τ' (h b))
    (hsquare : ∀a,e' (f a)=h (e a)) (g : special I A σ) :
    specialEquiv I C σ' D τ' e' he' (specialMap I A σ C σ' f hf g)=
      specialMap I B τ D τ' h hh (specialEquiv I A σ B τ e he g) := by
  apply Subtype.ext
  exact equiv_natural I A σ B τ e he C D σ' τ' e' he' f hf h hh hsquare g.val

end Feit.RingInvolutionUnitaryTransportR7

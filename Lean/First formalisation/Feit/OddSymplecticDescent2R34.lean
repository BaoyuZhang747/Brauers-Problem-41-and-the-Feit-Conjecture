import Feit.OddSymplecticRotation2R34

/-! The two-dimensional fixed-field descent used on the first symplectic plane.
This is the retained literal matrix descent specialized to the actual SL2
carrier; it imposes no rank-three subsystem assumption on the original group. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticDescent2R34
open Matrix
open scoped MatrixGroups

variable {k L : Type*} [Field k] [Finite k] [Field L]

theorem slMap_injective (e : k →+* L) :
    Function.Injective (SpecialLinearGroup.map e : SL(2, k) →* SL(2, L)) := by
  intro A B h
  apply Subtype.ext
  ext a b
  exact e.injective (congrArg (fun M : SL(2, L) => M a b) h)

theorem exists_sl_of_entries (e : k →+* L) (M : SL(2, L))
    (hM : ∀ a b, M a b ∈ Set.range e) :
    ∃ A : SL(2, k), SpecialLinearGroup.map e A = M := by
  choose entries hentries using hM
  let A : Matrix (Fin 2) (Fin 2) k := fun a b => entries a b
  have hA (a b : Fin 2) : e (A a b) = M a b := hentries a b
  have hm : e.mapMatrix A = (M : Matrix (Fin 2) (Fin 2) L) := Matrix.ext hA
  have hd : Matrix.det A = 1 := e.injective (by
    rw [e.map_det, hm, map_one]
    exact M.property)
  exact ⟨⟨A, hd⟩, Subtype.ext hm⟩

theorem exists_sl_of_fixed (e : k →+* L) (M : SL(2, L))
    (hM : ∀ a b, M a b ^ Nat.card k = M a b) :
    ∃ A : SL(2, k), SpecialLinearGroup.map e A = M := by
  apply exists_sl_of_entries e M
  intro a b
  exact (FiniteFieldFixedMatricesR3.pow_card_eq_iff_range e _).mp (hM a b)

variable {T : Type*} [Group T]

/-- The unique literal finite-field lift of a torus homomorphism. -/
def descend (e : k →+* L) (g : T →* SL(2, L))
    (hg : ∀ t a b, g t a b ^ Nat.card k = g t a b) : T →* SL(2, k) where
  toFun t := Classical.choose (exists_sl_of_fixed e (g t) (hg t))
  map_one' := by
    apply slMap_injective e
    rw [Classical.choose_spec (exists_sl_of_fixed e (g 1) (hg 1)), map_one, map_one]
  map_mul' x y := by
    apply slMap_injective e
    rw [map_mul (SpecialLinearGroup.map e),
      Classical.choose_spec (exists_sl_of_fixed e (g (x*y)) (hg (x*y))),
      Classical.choose_spec (exists_sl_of_fixed e (g x) (hg x)),
      Classical.choose_spec (exists_sl_of_fixed e (g y) (hg y)), map_mul]

theorem descend_map (e : k →+* L) (g : T →* SL(2, L))
    (hg : ∀ t a b, g t a b ^ Nat.card k = g t a b) (t : T) :
    SpecialLinearGroup.map e (descend e g hg t) = g t :=
  Classical.choose_spec (exists_sl_of_fixed e (g t) (hg t))

theorem descend_equivariant (e : k →+* L) (g : T →* SL(2, L))
    (hg : ∀ t a b, g t a b ^ Nat.card k = g t a b)
    (psi : MulAut T) (sigma : k ≃+* k) (sigmaL : L ≃+* L)
    (he : ∀ x, e (sigma x) = sigmaL (e x))
    (hpsi : ∀ t, g (psi t) = SpecialLinearGroup.map sigmaL.toRingHom (g t)) (t : T) :
    descend e g hg (psi t) = SpecialLinearGroup.map sigma.toRingHom (descend e g hg t) := by
  apply slMap_injective e
  rw [descend_map, hpsi]
  apply Subtype.ext
  ext a b
  change sigmaL (g t a b) = e (sigma (descend e g hg t a b))
  rw [he]
  exact congrArg sigmaL (congrArg (fun M : SL(2, L) => M a b) (descend_map e g hg t)).symm

theorem descend_commutes (e : k →+* L) (g : T →* SL(2, L))
    (hg : ∀ t a b, g t a b ^ Nat.card k = g t a b)
    (u : SL(2, k)) (hcomm : ∀ t, Commute (g t) (SpecialLinearGroup.map e u)) (t : T) :
    Commute (descend e g hg t) u := by
  change descend e g hg t * u = u * descend e g hg t
  apply slMap_injective e
  rw [map_mul, map_mul, descend_map]
  exact (hcomm t).eq

theorem descend_value (e : k →+* L) (g : T →* SL(2, L))
    (hg : ∀ t a b, g t a b ^ Nat.card k = g t a b)
    (t : T) (u : SL(2, k)) (hu : g t = SpecialLinearGroup.map e u) :
    descend e g hg t = u := by
  apply slMap_injective e
  rw [descend_map, hu]

end Feit.OddSymplecticDescent2R34

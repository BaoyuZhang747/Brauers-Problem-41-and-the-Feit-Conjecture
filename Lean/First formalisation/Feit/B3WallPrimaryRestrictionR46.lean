import Feit.B3UnitaryNoEightPrimeR45

/-! Apply the precise general Wall paired-primary restriction to the
SAME original subgroup and order-eight element. Wall supplies the full
orthogonal centralizer in its primary coordinates. The determinant
compatibility of this direct sum cuts the residual factor down to SO;
the left/right homomorphisms, their joint injectivity, commutation and
residual eighth-power condition are derived here. In particular, neither
an EighthSpectrum nor its desired joint-injectivity conclusion is assumed.
Identifying the Wall factors and the original eigenbasis is still a
precise source application, recorded separately with the q=3mod8 scope. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3WallPrimaryRestrictionR46

variable {F K S D R : Type*} [Field F] [Field K]
  [Group S] [Group D] [Group R]

def centralizerMap (inc : S →* D) (s : S) :
    Subgroup.centralizer ({s} : Set S) →*
      Subgroup.centralizer ({inc s} : Set D) where
  toFun c := ⟨inc (c : S), Subgroup.mem_centralizer_singleton_iff.mpr (by
    have hc := Subgroup.mem_centralizer_singleton_iff.mp c.property
    simpa only [map_mul] using congrArg inc hc)⟩
  map_one' := by apply Subtype.ext; exact map_one inc
  map_mul' a b := by apply Subtype.ext; exact map_mul inc (a : S) (b : S)

theorem centralizerMap_injective (inc : S →* D) (hinj : Function.Injective inc) (s : S) :
    Function.Injective (centralizerMap inc s) := by
  intro a b h
  apply Subtype.ext
  exact hinj (congrArg Subtype.val h)

variable (inc : S →* D) (s : S) (O : Subgroup R)
  (detD : D →* Fˣ) (detR : R →* Fˣ) (r : R)
  (wall : Subgroup.centralizer ({inc s} : Set D) ≃*
    Kˣ × (O ⊓ Subgroup.centralizer ({r} : Set R) : Subgroup R))
  (hdet : ∀ c : Subgroup.centralizer ({inc s} : Set D),
    detD (c : D) = detR ((wall c).2 : R))
  (hSO : ∀ x : S, detD (inc x) = 1)

def left : Subgroup.centralizer ({s} : Set S) →* Kˣ :=
  (MonoidHom.fst _ _).comp (wall.toMonoidHom.comp (centralizerMap inc s))

def right : Subgroup.centralizer ({s} : Set S) →* (O ⊓ detR.ker : Subgroup R) where
  toFun c := ⟨(wall (centralizerMap inc s c)).2,
    (wall (centralizerMap inc s c)).2.property.1, by
      change detR ((wall (centralizerMap inc s c)).2 : R) = 1
      rw [← hdet]
      exact hSO (c : S)⟩
  map_one' := by
    apply Subtype.ext
    change ((wall (centralizerMap inc s 1)).2 : R) = 1
    simp only [map_one, Prod.snd_one, OneMemClass.coe_one]
  map_mul' a b := by
    apply Subtype.ext
    change ((wall (centralizerMap inc s (a * b))).2 : R) = _
    simp only [map_mul, Prod.snd_mul, Subgroup.coe_mul]

theorem joint_injective (hinj : Function.Injective inc) :
    Function.Injective ((left inc s O r wall).prod (right inc s O detD detR r wall hdet hSO)) := by
  intro a b h
  apply centralizerMap_injective inc hinj s
  apply wall.injective
  apply Prod.ext
  · exact congrArg (fun x : Kˣ × (O ⊓ detR.ker : Subgroup R) => x.1) h
  · apply Subtype.ext
    exact congrArg (fun x : Kˣ × (O ⊓ detR.ker : Subgroup R) => (x.2 : R)) h

theorem right_commutes (c : Subgroup.centralizer ({s} : Set S)) :
    Commute r (right inc s O detD detR r wall hdet hSO c : R) := by
  exact (Subgroup.mem_centralizer_singleton_iff.mp
    (wall (centralizerMap inc s c)).2.property.2).symm

def selfCentralizer : Subgroup.centralizer ({s} : Set S) :=
  ⟨s, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

include hdet hSO in
theorem residual_eighth (hs : orderOf s = 8)
    (hself : ((wall (centralizerMap inc s (selfCentralizer s))).2 : R) = r) :
    r ^ 8 = 1 := by
  have hx : (selfCentralizer s) ^ 8 = 1 := by
    apply Subtype.ext
    change s ^ 8 = 1
    rw [← hs]
    exact pow_orderOf_eq_one s
  have hy := congrArg (fun x : Subgroup.centralizer ({s} : Set S) =>
    ((wall (centralizerMap inc s x)).2 : R)) hx
  simpa only [map_pow, map_one, Prod.pow_snd, Prod.snd_one,
    Subgroup.coe_pow, OneMemClass.coe_one, hself] using hy

end Feit.B3WallPrimaryRestrictionR46

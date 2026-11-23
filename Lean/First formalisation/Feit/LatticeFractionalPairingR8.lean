import Feit.ScalarPeriodDifferenceR8

/-! Descent of the fractional torus pairing in both variables. All lattice
maps are literal differences of adjoint rational operators. A fixed additive
evaluation kills integral pairings; this proves, rather than assumes, descent
through both integral cokernels. Geometric recognition remains separate. -/
noncomputable section
namespace Feit.LatticeFractionalPairingR8
variable (K M N X Y P : Type*) [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
variable (pair : M →ₗ[K] N →ₗ[K] K) (evaluate : K →+ P)
  (ix : X →+ M) (iy : Y →+ N)
  (T : Module.End K M) (S : Module.End K N)
  (DX : X →+ X) (DY : Y →+ Y) (D : M ≃ₗ[K] M)
  (hD : ∀z, D z=T z-z)
  (hX : ∀x, ix (DX x)=T (ix x)-ix x)
  (hY : ∀y, iy (DY y)=S (iy y)-iy y)
  (hAdj : ∀z w, pair (T z) w=pair z (S w))
  (hIntegral : ∀x y, evaluate (pair (ix x) (iy y))=0)

def value : X →+ Y →+ P where
  toFun x := evaluate.comp ((pair (D.symm (ix x))).toAddMonoidHom.comp iy)
  map_zero' := by ext y; simp
  map_add' x x' := by ext y; simp [map_add]

theorem value_apply (x : X) (y : Y) :
    value K M N X Y P pair evaluate ix iy D x y=
      evaluate (pair (D.symm (ix x)) (iy y)) := rfl

include hD hX hIntegral in
theorem left_relation (x : X) (y : Y) :
    value K M N X Y P pair evaluate ix iy D (DX x) y=0 := by
  rw [value_apply,hX,←hD,D.symm_apply_apply]
  exact hIntegral x y

include hD hY hAdj hIntegral in
theorem right_relation (x : X) (y : Y) :
    value K M N X Y P pair evaluate ix iy D x (DY y)=0 := by
  rw [value_apply,hY,map_sub,←hAdj]
  have hsub : pair (T (D.symm (ix x))) (iy y)-pair (D.symm (ix x)) (iy y)=
      pair (T (D.symm (ix x))-D.symm (ix x)) (iy y) := by
    simp only [map_sub,LinearMap.sub_apply]
  rw [hsub,←hD,D.apply_symm_apply]
  exact hIntegral x y

def rightQuotient : X →+ (Y ⧸ DY.range) →+ P where
  toFun x := QuotientAddGroup.lift DY.range
    (value K M N X Y P pair evaluate ix iy D x) (by
      rintro _ ⟨y,rfl⟩
      exact right_relation K M N X Y P pair evaluate ix iy T S DY D hD hY hAdj hIntegral x y)
  map_zero' := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective DY.range q
    change value K M N X Y P pair evaluate ix iy D 0 y=0
    simp
  map_add' x x' := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective DY.range q
    change value K M N X Y P pair evaluate ix iy D (x+x') y=
      value K M N X Y P pair evaluate ix iy D x y+
      value K M N X Y P pair evaluate ix iy D x' y
    simp

def quotientPair : (X ⧸ DX.range) →+ (Y ⧸ DY.range) →+ P :=
  QuotientAddGroup.lift DX.range
    (rightQuotient K M N X Y P pair evaluate ix iy T S DY D hD hY hAdj hIntegral) (by
      rintro _ ⟨x,rfl⟩
      apply AddMonoidHom.ext
      intro q
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective DY.range q
      change value K M N X Y P pair evaluate ix iy D (DX x) y=0
      exact left_relation K M N X Y P pair evaluate ix iy T DX D hD hX hIntegral x y)

theorem quotientPair_mk (x : X) (y : Y) :
    quotientPair K M N X Y P pair evaluate ix iy T S DX DY D
      (hD:=hD) (hX:=hX) (hY:=hY) (hAdj:=hAdj) (hIntegral:=hIntegral)
      (QuotientAddGroup.mk' DX.range x) (QuotientAddGroup.mk' DY.range y)=
      evaluate (pair (D.symm (ix x)) (iy y)) := rfl

end Feit.LatticeFractionalPairingR8

import Feit.CarterLiftAveragesR15
import Feit.CarterInnerFieldPowerR22
import Feit.CarterSplitFieldPeriodR21

/-! The original torus acts canonically on the SAME pinned additive root
parameters. An inner original field power fixes the torus orbit of parameter
one and its additive span. No scalar-linearity or orbit-generation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterTorusRootParameterActionR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

def rootParameterEquiv (a : I) : Multiplicative k ≃* C.rootGroup a :=
  (MonoidHom.ofInjective (pin.injective a)).trans
    (MulEquiv.subgroupCongr (pin.range_eq a))

theorem rootParameterEquiv_val (a : I) (u : Multiplicative k) :
    (rootParameterEquiv C pin a u : G) = pin.x a u := rfl

def torusParameterEquiv (a : I) (t : D.T) : MulAut (Multiplicative k) :=
  ((rootParameterEquiv C pin a).trans
    ((C.rootGroup a).normalizerMonoidHom
      ⟨t, CarterLiftAveragesR15.torus_le_normalizer_rootGroup C hBN a t.property⟩)).trans
    (rootParameterEquiv C pin a).symm

theorem torusParameterEquiv_value (a : I) (t : D.T) (u : Multiplicative k) :
    pin.x a (torusParameterEquiv C hBN pin a t u) =
      (t : G) * pin.x a u * (t : G)⁻¹ := by
  exact congrArg (fun y : C.rootGroup a => (y : G))
    ((rootParameterEquiv C pin a).apply_symm_apply
      ((C.rootGroup a).normalizerMonoidHom
        ⟨t, CarterLiftAveragesR15.torus_le_normalizer_rootGroup C hBN a t.property⟩
        (rootParameterEquiv C pin a u)))

def torusParameterAction (a : I) : D.T →* MulAut (Multiplicative k) where
  toFun := torusParameterEquiv C hBN pin a
  map_one' := by
    ext u
    apply pin.injective a
    change pin.x a (torusParameterEquiv C hBN pin a 1 u) = pin.x a u
    rw [torusParameterEquiv_value]
    simp
  map_mul' t s := by
    ext u
    apply pin.injective a
    change pin.x a (torusParameterEquiv C hBN pin a (t * s) u) =
      pin.x a (torusParameterEquiv C hBN pin a t
        (torusParameterEquiv C hBN pin a s u))
    simp only [torusParameterEquiv_value, Subgroup.coe_mul, mul_inv_rev]
    simp only [mul_assoc]

theorem torusParameterAction_value (a : I) (t : D.T) (u : Multiplicative k) :
    pin.x a (torusParameterAction C hBN pin a t u) =
      (t : G) * pin.x a u * (t : G)⁻¹ :=
  torusParameterEquiv_value C hBN pin a t u

def torusParameterOneSpan (a : I) : AddSubgroup k :=
  AddSubgroup.closure (Set.range fun t : D.T =>
    (torusParameterAction C hBN pin a t (Multiplicative.ofAdd (1 : k))).toAdd)

variable (hproduct : ReducedWordProduct C) (F : FieldAction C pin)

include hBN hproduct in
theorem field_power_parameter_action (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) (a : I) (u : k) :
    Multiplicative.ofAdd ((F.sigma ^ m) u) =
      torusParameterAction C hBN pin a
        ⟨g, CarterInnerFieldPowerR22.field_power_inner_implementer_mem_torus
          C hBN pin hproduct F m g hinner⟩ (Multiplicative.ofAdd u) := by
  apply pin.injective a
  calc
    pin.x a (Multiplicative.ofAdd ((F.sigma ^ m) u)) =
        (F.phi ^ m) (pin.x a (Multiplicative.ofAdd u)) :=
      (CarterSplitFieldPeriodR21.on_root_parameters_pow C pin F m a u).symm
    _ = g * pin.x a (Multiplicative.ofAdd u) * g⁻¹ :=
      congrArg (fun e : MulAut G => e (pin.x a (Multiplicative.ofAdd u))) hinner
    _ = _ := (torusParameterAction_value C hBN pin a
      ⟨g, CarterInnerFieldPowerR22.field_power_inner_implementer_mem_torus
        C hBN pin hproduct F m g hinner⟩ (Multiplicative.ofAdd u)).symm

include hBN hproduct in
theorem field_power_fixes_torus_parameter_one (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) (a : I) (t : D.T) :
    (F.sigma ^ m)
        (torusParameterAction C hBN pin a t (Multiplicative.ofAdd (1 : k))).toAdd =
      (torusParameterAction C hBN pin a t (Multiplicative.ofAdd (1 : k))).toAdd := by
  let tg : D.T := ⟨g, CarterInnerFieldPowerR22.field_power_inner_implementer_mem_torus
    C hBN pin hproduct F m g hinner⟩
  have hfix : torusParameterAction C hBN pin a tg (Multiplicative.ofAdd (1 : k)) =
      Multiplicative.ofAdd (1 : k) := by
    rw [← field_power_parameter_action C hBN pin hproduct F m g hinner a 1, map_one]
  apply Multiplicative.ofAdd.injective
  rw [field_power_parameter_action C hBN pin hproduct F m g hinner]
  change torusParameterAction C hBN pin a tg
      (torusParameterAction C hBN pin a t (Multiplicative.ofAdd (1 : k))) =
    torusParameterAction C hBN pin a t (Multiplicative.ofAdd (1 : k))
  rw [← MulAut.mul_apply, ← map_mul, hBN.torus_abelian tg t,
    map_mul, MulAut.mul_apply, hfix]

include hBN hproduct in
theorem field_power_fixes_torus_parameter_span (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) (a : I) (u : k)
    (hu : u ∈ torusParameterOneSpan C hBN pin a) : (F.sigma ^ m) u = u := by
  have hs : torusParameterOneSpan C hBN pin a ≤
      AddMonoidHom.eqLocus (F.sigma ^ m).toAddMonoidHom (AddMonoidHom.id k) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨t, rfl⟩
    exact field_power_fixes_torus_parameter_one C hBN pin hproduct F m g hinner a t
  exact hs hu

end Feit.CarterTorusRootParameterActionR23

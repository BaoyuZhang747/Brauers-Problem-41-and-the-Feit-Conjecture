import Feit.TypeA4PairE8ReflectionsR20
import Feit.ImportedLinearAlgebraRootSystemDefsR8

/-! The norm-two vectors of the original glued lattice form an integral root
datum with its actual integer pairing and reflections. This does not assume a
separate E8 realization or a classification of all norm-two vectors. -/
noncomputable section
namespace Feit.TypeA4PairRootDatumR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairGlueReflectionR20 TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20

def Root := {x : glued // pairForm x.val x.val = 2}

def coroot (r : Root) : Dual ℤ glued := (pairingHom r.val).toIntLinearMap

theorem coroot_apply (r : Root) (x : glued) : coroot r x = pairingHom r.val x := rfl

theorem coroot_injective : Function.Injective coroot := by
  intro r s h
  have he : pairingHom r.val (r.val - s.val) =
      pairingHom s.val (r.val - s.val) :=
    congrArg (fun f : Dual ℤ glued => f (r.val - s.val)) h
  have hz : pairingHom (r.val - s.val) (r.val - s.val) = 0 := by
    rw [map_sub, pairingHom_symmetric (r.val - s.val) r.val,
      pairingHom_symmetric (r.val - s.val) s.val, he, sub_self]
  have hq : pairForm (r.val - s.val).val (r.val - s.val).val = 0 := by
    change formHom (r.val - s.val) (r.val - s.val) = 0
    rw [← pairingHom_cast, hz, Int.cast_zero]
  have hv : r.val - s.val = 0 :=
    Subtype.ext ((pairForm_eq_zero_iff _).mp hq)
  exact Subtype.ext (sub_eq_zero.mp hv)

def reflectionPerm (r : Root) : Root ≃ Root where
  toFun s := ⟨reflection r.val s.val, by
    rw [reflection_isometry r.val s.val s.val r.property]
    exact s.property⟩
  invFun s := ⟨reflection r.val s.val, by
    rw [reflection_isometry r.val s.val s.val r.property]
    exact s.property⟩
  left_inv s := Subtype.ext (reflection_involutive r.val r.property s.val)
  right_inv s := Subtype.ext (reflection_involutive r.val r.property s.val)

theorem coroot_reflection (r s : Root) :
    coroot (reflectionPerm r s) = coroot s - pairingHom s.val r.val • coroot r := by
  have hformula (a b x : glued) :
      pairingHom (reflection a b) x =
        pairingHom b x - pairingHom b a * pairingHom a x := by
    rw [pairingHom_symmetric (reflection a b) x]
    change pairingHom x (b - pairingHom a b • a) = _
    rw [map_sub, map_zsmul]
    simp only [pairingHom_symmetric x b, pairingHom_symmetric x a,
      pairingHom_symmetric a b, Int.zsmul_eq_mul]
  apply LinearMap.ext
  intro x
  change pairingHom (reflection r.val s.val) x =
    pairingHom s.val x - pairingHom s.val r.val * pairingHom r.val x
  exact hformula r.val s.val x

def datum : RootDatum Root glued (Dual ℤ glued) := by
  letI : Module.Finite ℤ glued := Module.Finite.of_basis rootBasis
  letI : Module.Free ℤ glued := Module.Free.of_basis rootBasis
  exact
    { toLinearMap := Dual.eval ℤ glued
      root := ⟨Subtype.val, Subtype.val_injective⟩
      coroot := ⟨coroot, coroot_injective⟩
      root_coroot_two := fun r => pairingHom_self r.val r.property
      reflectionPerm := reflectionPerm
      reflectionPerm_root := fun _ _ => rfl
      reflectionPerm_coroot := fun r s => (coroot_reflection r s).symm }

theorem datum_root (r : Root) : datum.root r = r.val := rfl

theorem datum_coroot (r : Root) : datum.coroot r = coroot r := rfl

theorem datum_pairing (r s : Root) : datum.pairing r s = pairingHom s.val r.val := rfl

theorem datum_reflection (r : Root) :
    datum.reflection r = (reflectionEquiv r.val r.property).toIntLinearEquiv := by
  apply LinearEquiv.ext
  intro x
  rfl

def basisRoot (i : Fin 8) : Root := ⟨rootBasis i, rootBasis_norm i⟩

theorem basisRoot_pairing (i j : Fin 8) :
    datum.pairing (basisRoot i) (basisRoot j) = CartanMatrix.E₈ i j := by
  change pairingHom (rootBasis j) (rootBasis i) = _
  rw [pairingHom_symmetric, pairingHom_basis]

theorem basisRoot_reflection (i : Fin 8) :
    datum.reflection (basisRoot i) = simpleReflection i := by
  apply LinearEquiv.ext
  intro x
  rfl

theorem span_root_eq_top : Submodule.span ℤ (Set.range datum.root) = ⊤ := by
  apply top_unique
  rw [← rootBasis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨basisRoot i, rfl⟩

end Feit.TypeA4PairRootDatumR21

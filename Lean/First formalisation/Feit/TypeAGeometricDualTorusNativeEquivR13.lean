import Feit.TypeAGeometricDualTorusNativeImageR13

/-! The fixed group of the actual presentation constructed from a native
chart is multiplicatively equivalent to that SAME native rational torus.
The forward value is the original rational embedding. No converse geometric
recognition, reselected chart or coverage premise is introduced. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAGeometricDualTorusNativeEquivR13
open Matrix PairedCyclicProductToralDomainR9
open TypeAGeometricDualTorusFixedR12 TypeAGeometricDualTorusLeviR12
open TypeAGeometricDualTorusNativeImageR13

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0 < k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀ i j, D0.weight (v i) = D0.weight (v j) ↔ D0.weight i = D0.weight j)
  (H : Index r → GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀ j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer
    (Fin D0.n) D0.weight L)
  (lower : Bool) (T : TorusPair L p
    (PairedWordDatum.raw (TypeAOrderedReturnIdentificationR10.ordered
      F L p D0 r k hk sgn v hv H hH)) lower)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P
local notation "S" => TypeAGeometricDualTorusNativeR13.ofNative
  F L p D0 r k hk sgn v hv H hH lower T

def pointHom : fixedGroup F L p D0 r k hk sgn v hv H hH lower S →*
    dualTorusPoints L p W lower T where
  toFun z := ⟨rationalEmbedding F L p D0 r k hk sgn v hv H hH lower S z, by
    rw [← native_torus_image F L p D0 r k hk sgn v hv H hH lower T]
    exact ⟨z, trivial, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z t := Subtype.ext (map_mul _ z t)

theorem pointHom_bijective :
    Function.Bijective (pointHom F L p D0 r k hk sgn v hv H hH lower T) := by
  constructor
  · intro z t h
    apply rationalEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S
    exact congrArg (fun y : dualTorusPoints L p W lower T => y.val) h
  · intro y
    obtain ⟨y, hy⟩ := y
    rw [← native_torus_image F L p D0 r k hk sgn v hv H hH lower T] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩

def pointEquiv : fixedGroup F L p D0 r k hk sgn v hv H hH lower S ≃*
    dualTorusPoints L p W lower T :=
  MulEquiv.ofBijective (pointHom F L p D0 r k hk sgn v hv H hH lower T)
    (pointHom_bijective F L p D0 r k hk sgn v hv H hH lower T)

theorem pointEquiv_val (z : fixedGroup F L p D0 r k hk sgn v hv H hH lower S) :
    (pointEquiv F L p D0 r k hk sgn v hv H hH lower T z).val =
      rationalEmbedding F L p D0 r k hk sgn v hv H hH lower S z := rfl

end Feit.TypeAGeometricDualTorusNativeEquivR13

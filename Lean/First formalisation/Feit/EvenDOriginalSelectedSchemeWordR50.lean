import Feit.EvenDOriginalGeneralGraphWordR50
import Feit.EvenDOriginalSchemeRootR50
import Feit.GroupSchemePointEndPowerR11

/-! The SAME selected graph/field word has its required scheme power.
The finite actor order and exponent identity are the already constructed
outputs of the original general-Gamma word producer. Scheme commutation
and the actual graph/positive-field point squares remain precise original
inputs. The represented power is proved in End G, never inferred from
finite-point equality. This supplies hbase/heta for the existing correction
adapter without choosing another actor or changing the original model. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalSelectedSchemeWordR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11

/-- Internal same-selected-word connection to the represented scheme. -/
theorem original_selected_scheme_word
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    {Gamma C S X : Type} [Group Gamma] [Group C] [Group S] [Group X]
    (rho : Gamma × C →* MulAut S) (hrho : Function.Injective rho)
    (field : C) (g : Gamma) (d r f : ℕ)
    (horder : orderOf (rho (g, field ^ d)) = r) (hdf : d * r = f)
    (graph : Gamma →* Aut G) (Fp : End G)
    (hcomm : ∀ a : Gamma, Commute (Aut.toEnd G (graph a)) Fp)
    (graphX : Gamma →* MulAut X) (FpX : MulAut X)
    (eta : X →* (base k ⟶ G.X))
    (hgraph : ∀ (a : Gamma) (x : X),
      eta (graphX a x) = pointEnd k (Aut.toEnd G (graph a)) (eta x))
    (hfield : ∀ x : X, eta (FpX x) = pointEnd k Fp (eta x)) :
    (Aut.toEnd G (graph g) * Fp ^ d) ^ r = Fp ^ f ∧
    ∀ x : X, eta ((graphX g * FpX ^ d) x) =
      pointEnd k (Aut.toEnd G (graph g) * Fp ^ d) (eta x) := by
  have hp : (g, field ^ d) ^ r = 1 := by
    apply hrho
    rw [map_pow, map_one, ← horder]
    exact pow_orderOf_eq_one _
  have hg : g ^ r = 1 := congrArg Prod.fst hp
  let graphEnd : Gamma →* End G := (Aut.toEnd G).comp graph
  constructor
  · change (graphEnd g * Fp ^ d) ^ r = Fp ^ f
    have hc : Commute (graphEnd g) Fp := hcomm g
    rw [(hc.pow_right d).mul_pow, ← map_pow graphEnd,
      hg, map_one, one_mul, ← pow_mul, hdf]
  · intro x
    have hs : Function.Semiconj eta FpX (pointEnd k Fp) := hfield
    have hpx := hs.iterate_right d x
    rw [← FiniteTorusCharacterFourierR3.aut_pow_apply FpX,
      iterate_apply k Fp] at hpx
    change eta (graphX g ((FpX ^ d) x)) =
      pointEnd k (Aut.toEnd G (graph g)) (pointEnd k (Fp ^ d) (eta x))
    rw [hgraph, hpx] <;> rfl

set_option pp.maxSteps 20000 in
#check original_selected_scheme_word
end Feit.EvenDOriginalSelectedSchemeWordR50

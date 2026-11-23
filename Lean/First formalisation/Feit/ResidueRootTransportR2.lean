import Feit.ResidueBrauerCharacter

/-! Root inverses and Brauer functions in commuting coefficient diagrams.

Both diagrams use the same residue field and characteristic-zero target.
An actual ring map commutes with the actual reduction maps. Uniqueness of
the inverse on roots of unity then identifies the lifted roots. Summing the
actual modular eigenvalues gives equality of Brauer functions.

For a finite integral ring, its prime localization, and all algebraic
integers in C, the correct shape is a cospan from the finite integral ring:
the localization need not map into the ring of all algebraic integers.
The final theorem supports precisely this shape. No existence or independence
of arbitrary residue systems, basic sets, or modular representations is assumed.
-/

noncomputable section
namespace Feit.ResidueRootTransportR2

universe u

variable {O O' E K : Type u} [CommRing O] [CommRing O'] [Field E] [Field K]
  [Algebra O E] [Algebra O' E] [Algebra O K] [Algebra O' K]
  {n : ℕ}

/-- The two actual reductions commute with an explicit coefficient map.
Injectivity of the second reduction on roots identifies their inverses. -/
theorem map_inverse_root
    (r : CompatibleResidueRootLift O E n)
    (r' : CompatibleResidueRootLift O' E n)
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    (z : rootsOfUnity n E) :
    restrictRootsOfUnity i n (r.reductionEquiv.symm z) = r'.reductionEquiv.symm z := by
  apply r'.reduction_bijective.1
  apply Subtype.ext
  apply Units.ext
  change algebraMap O' E (i (r.liftRoot z)) = algebraMap O' E (r'.liftRoot z)
  rw [show algebraMap O' E (i (r.liftRoot z)) = algebraMap O E (r.liftRoot z) from
    DFunLike.congr_fun hred (r.liftRoot z), r.reduce_liftRoot, r'.reduce_liftRoot]

theorem map_liftRoot
    (r : CompatibleResidueRootLift O E n)
    (r' : CompatibleResidueRootLift O' E n)
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    (z : rootsOfUnity n E) : i (r.liftRoot z) = r'.liftRoot z :=
  congrArg (fun a : rootsOfUnity n O' => ((a : O'ˣ) : O'))
    (map_inverse_root r r' i hred z)

/-- Only values on the required roots are identified; the arbitrary total
extension of the lift away from those roots is irrelevant. -/
theorem map_lift_of_pow_eq_one [NeZero n]
    (r : CompatibleResidueRootLift O E n)
    (r' : CompatibleResidueRootLift O' E n)
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    {a : E} (ha : a ^ n = 1) : i (r.lift a) = r'.lift a := by
  let z : rootsOfUnity n E := rootsOfUnity.mkOfPowEq a ha
  change i (r.lift (z : Eˣ)) = r'.lift (z : Eˣ)
  rw [r.lift_coe, r'.lift_coe]
  exact map_liftRoot r r' i hred z

/-- The lifts have the same value in the fixed characteristic-zero target. -/
theorem target_lift_eq_of_pow_eq_one [NeZero n]
    (r : CompatibleResidueRootLift O E n)
    (r' : CompatibleResidueRootLift O' E n)
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    (htarget : (algebraMap O' K).comp i = algebraMap O K)
    {a : E} (ha : a ^ n = 1) :
    algebraMap O K (r.lift a) = algebraMap O' K (r'.lift a) := by
  calc
    algebraMap O K (r.lift a) = algebraMap O' K (i (r.lift a)) :=
      (DFunLike.congr_fun htarget (r.lift a)).symm
    _ = algebraMap O' K (r'.lift a) :=
      congrArg (algebraMap O' K) (map_lift_of_pow_eq_one r r' i hred ha)

variable {p : ℕ} {G V W : Type u} [Group G] [Finite G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- Transport the integral sum of actual prime-regular modular eigenvalues. -/
theorem integralValue_map (hp : p.Prime)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (r' : CompatibleResidueRootLift O' E (primeRegularExponent p G))
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    (ρ : Representation E G V) (g : PrimeRegularElement (G := G) p) :
    i (ResidueBrauerCharacter.integralValue r ρ g) =
      ResidueBrauerCharacter.integralValue r' ρ g := by
  let : NeZero (primeRegularExponent p G) := ⟨(primeRegularExponent_pos p G).ne'⟩
  unfold ResidueBrauerCharacter.integralValue
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  exact map_lift_of_pow_eq_one r r' i hred
    (ρ.charpolyRoot_pow_primeRegularExponent_eq_one hp g ha)

/-- Equality of the actual Brauer root-sum functions in the common target.
The residue representation is literally the same on both sides. -/
theorem character_eq (hp : p.Prime)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (r' : CompatibleResidueRootLift O' E (primeRegularExponent p G))
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    (htarget : (algebraMap O' K).comp i = algebraMap O K)
    (ρ : Representation E G V) :
    ResidueBrauerCharacter.character (K := K) r ρ =
      ResidueBrauerCharacter.character (K := K) r' ρ := by
  funext g
  unfold ResidueBrauerCharacter.character
  calc
    algebraMap O K (ResidueBrauerCharacter.integralValue r ρ g) =
        algebraMap O' K (i (ResidueBrauerCharacter.integralValue r ρ g)) :=
      (DFunLike.congr_fun htarget _).symm
    _ = algebraMap O' K (ResidueBrauerCharacter.integralValue r' ρ g) :=
      congrArg (algebraMap O' K) (integralValue_map hp r r' i hred ρ g)

/-- Equivalent representations in the common residue field give the same
function after coefficient transport. This also applies to two actual
scalar extensions once an E-linear representation equivalence is supplied. -/
theorem character_eq_of_equiv (hp : p.Prime)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (r' : CompatibleResidueRootLift O' E (primeRegularExponent p G))
    (i : O →+* O') (hred : (algebraMap O' E).comp i = algebraMap O E)
    (htarget : (algebraMap O' K).comp i = algebraMap O K)
    {ρ : Representation E G V} {τ : Representation E G W}
    (e : Representation.Equiv ρ τ) :
    ResidueBrauerCharacter.character (K := K) r ρ =
      ResidueBrauerCharacter.character (K := K) r' τ :=
  (character_eq hp r r' i hred htarget ρ).trans
    (ResidueBrauerCharacter.character_equiv r' e)

variable {O₀ : Type u} [CommRing O₀] [Algebra O₀ E] [Algebra O₀ K]

/-- Compare the localization and global-integral conventions through their
common finite integral subring. No map from the localization to the global
integral ring is needed or asserted. -/
theorem character_eq_of_common_integral_ring (hp : p.Prime)
    (r₀ : CompatibleResidueRootLift O₀ E (primeRegularExponent p G))
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (r' : CompatibleResidueRootLift O' E (primeRegularExponent p G))
    (i : O₀ →+* O) (j : O₀ →+* O')
    (hi : (algebraMap O E).comp i = algebraMap O₀ E)
    (hj : (algebraMap O' E).comp j = algebraMap O₀ E)
    (hiK : (algebraMap O K).comp i = algebraMap O₀ K)
    (hjK : (algebraMap O' K).comp j = algebraMap O₀ K)
    (ρ : Representation E G V) :
    ResidueBrauerCharacter.character (K := K) r ρ =
      ResidueBrauerCharacter.character (K := K) r' ρ :=
  (character_eq hp r₀ r i hi hiK ρ).symm.trans (character_eq hp r₀ r' j hj hjK ρ)

end Feit.ResidueRootTransportR2

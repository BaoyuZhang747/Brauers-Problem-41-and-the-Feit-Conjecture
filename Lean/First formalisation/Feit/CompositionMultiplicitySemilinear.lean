import Feit.CompositionMultiplicityExact

/-! Actual Jordan-Hoelder multiplicities are preserved by a ring isomorphism
and compatible semilinear equivalences of the tested simple module and ambient
module. The proof transports an actual composition series and every quotient
factor; it assumes no character or decomposition identity. -/

noncomputable section
namespace Feit.CompositionMultiplicity

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u
variable {R S M N T U : Type u} [Ring R] [Ring S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup T] [Module R T] [AddCommGroup U] [Module S U]
  (φ : R ≃+* S)

def semilinearMapSeries (e : M ≃ₛₗ[RingHomClass.toRingHom φ] N)
    (s : CompositionSeries (Submodule R M)) : CompositionSeries (Submodule S N) :=
  s.map ⟨Submodule.map e.toLinearMap, Submodule.map_covBy_of_injective e.injective⟩

/-- Semilinear quotient transport for an actual pair of nested submodules. -/
def semilinearFactorEquiv (e : M ≃ₛₗ[RingHomClass.toRingHom φ] N)
    (A B : Submodule R M) (hAB : A ≤ B) :
    (B ⧸ A.comap B.subtype) ≃ₛₗ[RingHomClass.toRingHom φ]
      (B.map e.toLinearMap ⧸ (A.map e.toLinearMap).comap (B.map e.toLinearMap).subtype) := by
  let E : B ≃ₛₗ[RingHomClass.toRingHom φ] B.map e.toLinearMap :=
    Submodule.equivMapOfInjective e.toLinearMap e.injective B
  apply Submodule.Quotient.equiv _ _ E
  ext y
  constructor
  · intro hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    change (y : N) ∈ A.map e.toLinearMap
    rw [← hxy]
    exact Submodule.mem_map_of_mem (show (x : M) ∈ A from hx)
  · intro hy
    change (y : N) ∈ A.map e.toLinearMap at hy
    rcases Submodule.mem_map.mp hy with ⟨a, ha, hay⟩
    let x : B := ⟨a, hAB ha⟩
    apply Submodule.mem_map.mpr
    refine ⟨x, ha, ?_⟩
    apply Subtype.ext
    exact hay

theorem indicator_semilinear {X Y : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    (eT : T ≃ₛₗ[RingHomClass.toRingHom φ] U) (eX : X ≃ₛₗ[RingHomClass.toRingHom φ] Y) :
    indicator (R := R) T X = indicator (R := S) U Y := by
  classical
  have h : Nonempty (T ≃ₗ[R] X) ↔ Nonempty (U ≃ₗ[S] Y) := by
    constructor
    · rintro ⟨a⟩
      exact ⟨eT.symm.trans (a.trans eX)⟩
    · rintro ⟨a⟩
      exact ⟨eT.trans (a.trans eX.symm)⟩
  simp only [indicator, h]

theorem seriesMultiplicity_semilinear
    (eT : T ≃ₛₗ[RingHomClass.toRingHom φ] U) (eM : M ≃ₛₗ[RingHomClass.toRingHom φ] N)
    (s : CompositionSeries (Submodule R M)) :
    seriesMultiplicity T s = seriesMultiplicity U (semilinearMapSeries φ eM s) := by
  classical
  unfold seriesMultiplicity
  apply Finset.sum_congr rfl
  intro i _
  exact indicator_semilinear φ eT
    (semilinearFactorEquiv φ eM (s (Fin.castSucc i)) (s (Fin.succ i)) (s.step i).le)

/-- Coefficients are preserved under the actual semilinear module transport. -/
theorem multiplicity_semilinear
    [IsNoetherian R M] [IsArtinian R M] [IsNoetherian S N] [IsArtinian S N]
    (eT : T ≃ₛₗ[RingHomClass.toRingHom φ] U) (eM : M ≃ₛₗ[RingHomClass.toRingHom φ] N) :
    multiplicity (R := R) T M = multiplicity (R := S) U N := by
  let s := chosenSeries (R := R) M
  have hhead : (semilinearMapSeries φ eM s).head = ⊥ := by
    change (s.head).map eM.toLinearMap = ⊥
    rw [chosenSeries_head, Submodule.map_bot]
  have hlast : (semilinearMapSeries φ eM s).last = ⊤ := by
    change (s.last).map eM.toLinearMap = ⊤
    rw [chosenSeries_last, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr eM.surjective
  rw [multiplicity_eq_series U N (semilinearMapSeries φ eM s) hhead hlast]
  exact seriesMultiplicity_semilinear φ eT eM s

end Feit.CompositionMultiplicity

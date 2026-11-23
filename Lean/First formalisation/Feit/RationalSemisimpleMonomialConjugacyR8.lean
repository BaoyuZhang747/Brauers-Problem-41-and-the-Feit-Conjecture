import Feit.ProjectiveSpectralStandardizationR8
import Feit.RationalSemisimpleSourceConjugacyR8

/-! Rational normalization for arbitrary actual monomial Frobenius. The SAME
matrix Lang solution transports the original source point and the finite
conjugator into the original fixed group. No arbitrary projective transporter
is declared rational, and every positive-cycle Lang instance is explicit. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalSemisimpleMonomialConjugacyR8
open Matrix MatrixPermutationConjugationR3 ProjectiveDiagonalCentralizerR6
open StandardUnitaryMatrixActionsR7 WeightCentralizerFrobeniusPowerR6
open ProjectiveMatrixFrobeniusR7 InnerTwistFixedCoordinatesR6
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open RationalSemisimpleScalarLabelsR8

 theorem pullback_fixed (I L:Type*) [Fintype I] [DecidableEq I] [Field L]
    (e:Equiv.Perm I) (b:Bool) (sigma:L≃+*L) (T:GeneralLinearGroup I L)
    (hT:T⁻¹*matrixAction L sigma b T=permutationUnit L e)
    (g:GeneralLinearGroup I L) (hg:matrixAction L sigma b g=g) :
    ambient I L e b sigma (T⁻¹*g*T)=T⁻¹*g*T := by
  rw [SourceOptionalWordMatrixR8.ambient_eq,map_mul,map_mul,map_inv,
    solution_equation (matrixAction L sigma b) (permutationUnit L e) T hT,hg]
  group

 theorem pullback_conjugacy (I L:Type*) [Fintype I] [DecidableEq I] [Field L]
    (T u a:GeneralLinearGroup I L) (s:ProjGenLinGroup I L)
    (hs:ProjGenLinGroup.mk (u*a*u⁻¹)=
      ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹) :
    ProjGenLinGroup.mk ((T⁻¹*u*T)*(T⁻¹*a*T)*(T⁻¹*u*T)⁻¹)=s := by
  have hm : (T⁻¹*u*T)*(T⁻¹*a*T)*(T⁻¹*u*T)⁻¹=T⁻¹*(u*a*u⁻¹)*T := by group
  rw [hm,map_mul,map_mul,map_inv,hs]
  group

variable (F L:Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n:ℕ) (hn:0<n) (e:Equiv.Perm (Fin n))

theorem linear_source (hLang:LinearStatement F L)
    (hCycles:∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (s:ProjGenLinGroup (Fin n) L)
    (hs:action (Fin n) L e false (qFrobeniusEquiv F L) s=s)
    (hsemi:∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹)) :
    ∃T:GeneralLinearGroup (Fin n) L,
      T⁻¹*matrixAction L (qFrobeniusEquiv F L) false T=permutationUnit L e ∧
      ∃d:ℕ,∃hd:0<d,
        letI : Finite (fixedTorus (scalarFrobenius F L) d) :=
          (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype
        letI : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
        ∃lam:ScalarLabels L (scalarFrobenius F L) d n,
        ∃u:GeneralLinearGroup (Fin n) F,
          let v := T⁻¹*unitEmbedding (algebraMap F L) u*T
          let a := T⁻¹*unitEmbedding (algebraMap F L)
            (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang)*T
          ambient (Fin n) L e false (qFrobeniusEquiv F L) v=v ∧
          ambient (Fin n) L e false (qFrobeniusEquiv F L) a=a ∧
          ProjGenLinGroup.mk (v*a*v⁻¹)=s := by
  obtain ⟨T,hT,hfix,hsem⟩ := ProjectiveSpectralStandardizationR8.linear_standardization
    F L n hn e hLang s hs hsemi
  obtain ⟨d,hd,hlabel⟩ := RationalSemisimpleSourceConjugacyR8.linear_source
    F L n hn hLang hCycles _ hfix hsem
  refine ⟨T,hT,d,hd,?_⟩
  letI : Finite (fixedTorus (scalarFrobenius F L) d) :=
          (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype
  letI : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
  obtain ⟨lam,u,hu⟩ := hlabel
  refine ⟨lam,u,?_,?_,?_⟩
  · apply pullback_fixed (Fin n) L e false (qFrobeniusEquiv F L) T hT
    exact (StandardLinearFixedPointsR6.equiv F L n u).property
  · apply pullback_fixed (Fin n) L e false (qFrobeniusEquiv F L) T hT
    exact (StandardLinearFixedPointsR6.equiv F L n
      (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang)).property
  · apply pullback_conjugacy (Fin n) L T _ _ s
    simpa only [map_mul,map_inv] using hu

variable (K:Type*) [Field K] [Algebra F K] (hquad:Module.finrank F K=2) (iK:K→ₐ[F]L)

theorem unitary_source (hLang:UnitaryStatement F L)
    (hCycles:∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hOddCycles:∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (s:ProjGenLinGroup (Fin n) L)
    (hs:action (Fin n) L e true (qFrobeniusEquiv F L) s=s)
    (hsemi:∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹)) :
    ∃T:GeneralLinearGroup (Fin n) L,
      T⁻¹*matrixAction L (qFrobeniusEquiv F L) true T=permutationUnit L e ∧
      ∃d:ℕ,∃hd:0<d,
        letI : Finite (fixedTorus (inverseFrobenius F L) d) :=
          (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d hd).to_subtype
        letI : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
        ∃lam:ScalarLabels L (inverseFrobenius F L) d n,
        ∃u:CenteredStandardUnitaryGroupR3.standardGU F K hquad n,
          let v := T⁻¹*unitEmbedding iK.toRingHom u.val*T
          let a := T⁻¹*unitEmbedding iK.toRingHom
            (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad iK).val*T
          ambient (Fin n) L e true (qFrobeniusEquiv F L) v=v ∧
          ambient (Fin n) L e true (qFrobeniusEquiv F L) a=a ∧
          ProjGenLinGroup.mk (v*a*v⁻¹)=s := by
  have hF : StandardUnitaryFixedPointsR6.standardF F L n=matrixAction L (qFrobeniusEquiv F L) true := by
    ext g
    rw [StandardUnitaryFixedPointsR6.standardF_apply]
    rfl
  obtain ⟨T,hT,hfix,hsem⟩ := ProjectiveSpectralStandardizationR8.unitary_standardization
    F L n hn e hLang s hs hsemi
  obtain ⟨d,hd,hlabel⟩ := RationalSemisimpleSourceConjugacyR8.unitary_source
    F L n hn K hquad iK hLang hCycles hOddCycles _ hfix hsem
  refine ⟨T,hT,d,hd,?_⟩
  letI : Finite (fixedTorus (inverseFrobenius F L) d) :=
          (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d hd).to_subtype
  letI : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
  obtain ⟨lam,u,hu⟩ := hlabel
  refine ⟨lam,u,?_,?_,?_⟩
  · apply pullback_fixed (Fin n) L e true (qFrobeniusEquiv F L) T hT
    have hx := (StandardUnitaryFixedPointsR6.equiv F L n K hquad iK u).property
    change StandardUnitaryFixedPointsR6.standardF F L n _=_ at hx
    rw [hF] at hx
    exact hx
  · apply pullback_fixed (Fin n) L e true (qFrobeniusEquiv F L) T hT
    have hx := (StandardUnitaryFixedPointsR6.equiv F L n K hquad iK
      (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad iK)).property
    change StandardUnitaryFixedPointsR6.standardF F L n _=_ at hx
    rw [hF] at hx
    exact hx
  · apply pullback_conjugacy (Fin n) L T _ _ s
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv] using hu

end Feit.RationalSemisimpleMonomialConjugacyR8

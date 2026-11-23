import Feit.E7OrderSixCoweightIndex

/-! The natural quotient comparison after adjoining v/2 to both lattices. -/
noncomputable section
namespace Feit.E7OrderSixLattice

theorem corootInCoweight_injective : Function.Injective corootInCoweight := by
  intro x y h
  exact integralEmbedding_injective (congrArg Subtype.val h)

theorem twice_halfCoweight : (2 : ℤ) • halfCoweight = corootInCoweight centralVector :=
  Subtype.ext twice_halfCentral

def adjointTotal : AddSubgroup coweightLattice :=
  rootLattice.map corootInCoweight ⊔ AddSubgroup.zmultiples halfCoweight

theorem adjointTotal_preimage : adjointTotal.comap corootInCoweight = totalLattice := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨z,hz,rfl⟩ := ha
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have he' : integralEmbedding z + n • halfCentral = integralEmbedding x :=
      congrArg Subtype.val he
    have hn : n • halfCentral ∈ integralLattice := by
      refine ⟨x-z, ?_⟩
      rw [map_sub]
      exact (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using he')).symm
    obtain ⟨k,hk⟩ := (half_multiple_integral_iff n).mp hn
    have hx' : x = z + k • centralVector := by
      apply corootInCoweight_injective
      rw [← he, hk, map_add, map_zsmul, mul_smul, smul_comm, twice_halfCoweight]
    rw [hx']
    exact AddSubgroup.add_mem_sup hz (AddSubgroup.mem_zmultiples_iff.mpr ⟨k,rfl⟩)
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    change corootInCoweight (a+n • centralVector) ∈ adjointTotal
    rw [map_add, map_zsmul, ← twice_halfCoweight, ← mul_smul]
    exact AddSubgroup.add_mem_sup ⟨a,ha,rfl⟩
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨n*2,rfl⟩)

def corootToAdjointQuotient : Lattice →+ coweightLattice ⧸ adjointTotal :=
  (QuotientAddGroup.mk' adjointTotal).comp corootInCoweight

theorem corootToAdjointQuotient_kernel : corootToAdjointQuotient.ker = totalLattice := by
  ext x
  change (QuotientAddGroup.mk (corootInCoweight x) : coweightLattice ⧸ adjointTotal) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact SetLike.ext_iff.mp adjointTotal_preimage x

theorem corootToAdjointQuotient_surjective : Function.Surjective corootToAdjointQuotient := by
  intro q
  obtain ⟨x,rfl⟩ := (QuotientAddGroup.mk'_surjective adjointTotal) q
  obtain ⟨z,n,hx⟩ := (coweight_decomposition x.1).mp x.2
  have hx' : x = corootInCoweight z + n • halfCoweight := Subtype.ext hx
  refine ⟨z, ?_⟩
  change QuotientAddGroup.mk' adjointTotal (corootInCoweight z) =
    QuotientAddGroup.mk' adjointTotal x
  rw [hx', map_add]
  have hn : QuotientAddGroup.mk' adjointTotal (n • halfCoweight) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩))
  rw [hn, add_zero]

def enlargementQuotientEquiv :
    Lattice ⧸ totalLattice ≃+ coweightLattice ⧸ adjointTotal :=
  (QuotientAddGroup.quotientAddEquivOfEq corootToAdjointQuotient_kernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective corootToAdjointQuotient
      corootToAdjointQuotient_surjective)

theorem enlargementQuotientEquiv_mk (x : Lattice) :
    enlargementQuotientEquiv (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (corootInCoweight x) := rfl

def adjointTotalQuotientEquiv : coweightLattice ⧸ adjointTotal ≃+ (ZMod 3 × ZMod 3) :=
  enlargementQuotientEquiv.symm.trans totalQuotientEquiv

theorem adjointTotal_index : adjointTotal.index = 9 := by
  change Nat.card (coweightLattice ⧸ adjointTotal) = 9
  rw [Nat.card_congr adjointTotalQuotientEquiv.toEquiv]
  simp

def halfCentralLine : AddSubgroup coweightLattice := AddSubgroup.zmultiples halfCoweight
def fullCentralLine : AddSubgroup coweightLattice :=
  AddSubgroup.zmultiples (corootInCoweight centralVector)

theorem fullCentralLine_le_halfCentralLine : fullCentralLine ≤ halfCentralLine := by
  rintro x ⟨k,rfl⟩
  change k • corootInCoweight centralVector ∈ halfCentralLine
  rw [← twice_halfCoweight, ← mul_smul]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k*2,rfl⟩

def centralParity : halfCentralLine →+ ZMod 2 := weightParity.comp halfCentralLine.subtype

theorem centralParity_surjective : Function.Surjective centralParity := by
  intro a
  fin_cases a
  · exact ⟨0, map_zero _⟩
  · exact ⟨⟨halfCoweight, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩⟩,
      weightParity_half⟩

theorem centralLine_kernel :
    fullCentralLine.comap halfCentralLine.subtype = centralParity.ker := by
  ext x
  change x.1 ∈ fullCentralLine ↔ weightParity x.1 = 0
  constructor
  · rintro ⟨k,hk⟩
    rw [← hk, map_zsmul, weightParity_integer, smul_zero]
  · intro hx
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp x.2
    have hp : (n : ZMod 2) = 0 := by
      rw [← hn, map_zsmul, weightParity_half] at hx
      simpa using hx
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hp
    norm_num at hk
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    rw [← twice_halfCoweight, ← mul_smul, mul_comm, ← hk, hn]

def centralEnlargementQuotientEquiv :
    halfCentralLine ⧸ fullCentralLine.comap halfCentralLine.subtype ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq centralLine_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective centralParity centralParity_surjective)

theorem centralEnlargement_index_two :
    (fullCentralLine.comap halfCentralLine.subtype).index = 2 := by
  rw [centralLine_kernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr centralParity_surjective]
  simp

/-- The half-vector enlargement creates no new points in the derived rational span. -/
theorem coweight_in_rootSpan_is_integral (x : RationalSpace)
    (hx : x ∈ coweightLattice) (hr : x ∈ rationalRootSpan) : x ∈ integralLattice := by
  obtain ⟨z,n,hz⟩ := (coweight_decomposition x).mp hx
  have he := (mem_rationalRootSpan x).mp hr
  rw [hz] at he
  change (z 2 : ℚ) + (n : ℚ) * ((1/2 : ℚ) * centralVector 2) =
    (z 4 : ℚ) + (n : ℚ) * ((1/2 : ℚ) * centralVector 4) at he
  change (z 2 : ℚ) + (n : ℚ) * ((1/2 : ℚ) * 0) =
    (z 4 : ℚ) + (n : ℚ) * ((1/2 : ℚ) * (-3)) at he
  have hn0 : 2*(z 2-z 4)+3*n = 0 := by
    have hq : (2 : ℚ)*((z 2 : ℚ)-(z 4 : ℚ))+3*(n : ℚ) = 0 := by linarith
    exact_mod_cast hq
  have hn : (2 : ℤ) ∣ n := by omega
  obtain ⟨w,hw⟩ := (half_multiple_integral_iff n).mpr hn
  refine ⟨z+w, ?_⟩
  rw [map_add, hw]
  exact hz.symm

theorem coweight_rootSpan_intersection (x : RationalSpace) :
    x ∈ coweightLattice ∧ x ∈ rationalRootSpan ↔
      x ∈ saturatedLattice.map integralEmbedding := by
  constructor
  · rintro ⟨hx,hr⟩
    obtain ⟨z,rfl⟩ := coweight_in_rootSpan_is_integral x hx hr
    exact ⟨z, (rational_span_intersection z).mp hr, rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨integral_le_coweight ⟨z,rfl⟩, (rational_span_intersection z).mpr hz⟩

end Feit.E7OrderSixLattice

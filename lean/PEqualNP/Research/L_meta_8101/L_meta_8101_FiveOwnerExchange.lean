import PEqualNP.Research.L_meta_8101.L_meta_8101_FourSharedExclusion
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem pairedOnColors {f : V → OperandId 20} {j} (c : Bool) :
    j ∈ paired f ↔ j ∈ ownerSides f c ∧ j ∈ ownerSides f (!c) := by
  cases c
  · exact Finset.mem_inter.trans and_comm
  · exact Finset.mem_inter

/-- Moving one tagged vertex to a previously unowned admissible operand
frees exactly its shared operand. -/
theorem exchangeTaggedOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p i} (pt : p ∈ tagged f c) (unused : ∀ v, f v ≠ i) (eligible : Owns K.A K.B p i) :
    ∃ g : V → OperandId 20, (∀ v, Owns K.A K.B v (g v)) ∧ PrefersSingles K.A K.B g ∧
      paired g = (paired f).erase (f p) := by
  classical
  let g (v : V) := if v = p then i else f v
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have pd := taggedInCore ho pref c pt
  have other (v) (vc : v ∈ sameColor (!c)) : v ≠ p := fun e =>
    negFlip c ((mem_sameColor.mp vc).symm.trans ((congrArg color e).trans pc))
  have opp {j} : j ∈ ownerSides g (!c) ↔ j ∈ ownerSides f (!c) := by
    constructor <;> intro h <;> obtain ⟨v,vc,eq⟩ := Finset.mem_image.mp h <;>
      exact Finset.mem_image.mpr ⟨v,vc,by simpa [g,other v vc] using eq⟩
  refine ⟨g,?_,?_,?_⟩
  · intro v
    by_cases eq : v = p
    · simpa [g,eq] using eligible
    · simpa [g,eq] using ho v
  · intro v hv
    by_cases eq : v = p
    · exact ((coreMem.mp pd).2 (eq ▸ hv)).elim
    · simpa [g,eq] using pref v hv
  · ext j
    rw [pairedOnColors c,Finset.mem_erase,pairedOnColors c,opp]
    constructor
    · rintro ⟨eg,ef⟩
      obtain ⟨v,vc,vj⟩ := Finset.mem_image.mp eg
      obtain ⟨z,zc,zj⟩ := Finset.mem_image.mp ef
      have vp : v ≠ p := by
        intro eq
        have ij : i = j := by simpa [g,eq] using vj
        exact unused z (zj.trans ij.symm)
      have fj : f v = j := by simpa [g,vp] using vj
      refine ⟨fun eq => vp (sameOwnerInjective ho ((mem_sameColor.mp vc).trans pc.symm) (fj.trans eq)),
        Finset.mem_image.mpr ⟨v,vc,fj⟩,Finset.mem_image.mpr ⟨z,zc,zj⟩⟩
    · rintro ⟨ne,fg,fo⟩
      obtain ⟨v,vc,vj⟩ := Finset.mem_image.mp fg
      have vp : v ≠ p := fun eq => ne (vj.symm.trans (congrArg f eq))
      exact ⟨Finset.mem_image.mpr ⟨v,vc,by simpa [g,vp] using vj⟩,fo⟩

theorem fiveTagCannotOwnUnused (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c p i} (pt : p ∈ tagged f c)
    (unused : ∀ v, f v ≠ i) : ¬ Owns K.A K.B p i := by
  intro hi
  obtain ⟨g,go,gp,ge⟩ := exchangeTaggedOwner K ho pref pt unused hi
  apply noFourShared K go gp
  rw [ge,Finset.card_erase_of_mem (Finset.mem_filter.mp pt).2,five]

end Cached8101
#print axioms Cached8101.fiveTagCannotOwnUnused

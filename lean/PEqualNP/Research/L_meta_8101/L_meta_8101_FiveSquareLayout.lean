import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedSevenFloor
namespace Cached8101.FiveSquare
open SixCore (core coreMem taggedInCore taggedEquiv)
open SixReverse (blocks blocksLeft blocksRight)

def side (c d : Bool) := if d then !c else c

theorem flipSide (c d) : side c (!d) = !(side c d) := by cases d <;> simp [side]

structure Signs (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  J : Bool → OperandId 20
  H : OperandId 20
  free : ∀ d s, s ∈ freeFor K f (side c d) → s = J d ∨ s = H
  full : ∀ p ∈ core K.A K.B (side c false), p ∈ vertices K.A K.B (J false)
  pure : ∀ d p, p ∈ core K.A K.B (side c d) →
    p ∈ vertices K.A K.B (J d) ∨ ∃ b ∈ pureSigns K f (side c d), b = H ∧ p ∈ vertices K.A K.B H

theorem hasSigns (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) : ∃ c, Nonempty (Signs K f c) := by
  classical
  obtain ⟨c,j,single⟩ := someUniquePure K ho pref five
  obtain ⟨k,kp⟩ := pureNonempty K ho pref five (!c)
  have jp : j ∈ pureSigns K f c := single ▸ Finset.mem_singleton_self j
  let U := unusedSigns f
  have ju : j ∈ U := (Finset.mem_filter.mp jp).1
  have ku : k ∈ U := (Finset.mem_filter.mp kp).1
  have jk : j ≠ k := fun e => (Finset.mem_sdiff.mp (pureSubsetFree jp)).2 (e ▸ kp)
  have card : U.card + 2 = (paired f).card := sharedUnusedCount ho
  have e1 := Finset.card_erase_add_one ku
  have j' := Finset.mem_erase.mpr ⟨jk,ju⟩
  have e2 := Finset.card_erase_add_one (j' : j ∈ U.erase k)
  obtain ⟨s,sole⟩ := Finset.card_eq_one.mp (show ((U.erase k).erase j).card = 1 by omega)
  have all (i) (iu : i ∈ U) : i = j ∨ i = k ∨ i = s := by
    by_cases eq : i = j
    · exact .inl eq
    by_cases ek : i = k
    · exact .inr (.inl ek)
    exact .inr (.inr (Finset.mem_singleton.mp (sole ▸ Finset.mem_erase.mpr ⟨eq,Finset.mem_erase.mpr ⟨ek,iu⟩⟩)))
  let J (d : Bool) := if d then k else j
  have free (d : Bool) (i : OperandId 20) (hi : i ∈ freeFor K f (side c d)) : i = J d ∨ i = s := by
    obtain ⟨un,opp⟩ := Finset.mem_sdiff.mp hi
    obtain eq | eq | eq := all i un
    · cases d
      · exact .inl eq
      · exact (opp (by simpa [side,eq] using jp)).elim
    · cases d
      · exact (opp (by simpa [side,eq] using kp)).elim
      · exact .inl eq
    · exact .inr eq
  refine ⟨c,⟨J,s,free,?_,?_⟩⟩
  · intro p hp
    obtain ⟨i,ip,_,hit⟩ := corePureSign K ho (c := c) (p := p) hp
    change p ∈ vertices K.A K.B j
    exact (Finset.mem_singleton.mp (single ▸ ip)) ▸ (Finset.mem_inter.mp hit).1
  · intro d p hp
    obtain ⟨i,ip,ifree,hit⟩ := corePureSign K ho (c := side c d) (p := p) hp
    rcases free d i ifree with eq|eq
    · exact .inl (eq ▸ (Finset.mem_inter.mp hit).1)
    · exact .inr ⟨i,ip,eq,eq ▸ (Finset.mem_inter.mp hit).1⟩

end Cached8101.FiveSquare
#print axioms Cached8101.FiveSquare.hasSigns

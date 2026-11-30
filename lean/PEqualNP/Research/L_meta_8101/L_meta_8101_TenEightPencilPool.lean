import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightTagDemand
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
theorem tagMass (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (demand : ∀p∈tagged f (!c),1≤(backupsOf K f (!c) p).card) :
    2*(paired f).card≤∑w∈core K.A K.B c,(coreClients K f (!c) w).card := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let U := D\T
  let C := coreClients K f (!c)
  have cv : tagged f (!c) ⊆ U.biUnion C := by
    intro p pm
    obtain ⟨w,wm⟩ := Finset.card_pos.mp (demand p pm)
    obtain ⟨ex,hit⟩ := Finset.mem_filter.mp wm
    exact Finset.mem_biUnion.mpr ⟨w,by simpa only [extraOwners,Bool.not_not] using ex,Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) pm,hit⟩⟩
  have lb := (Finset.card_le_card cv).trans Finset.card_biUnion_le
  rw [taggedCount ho] at lb
  have tg (w) (wm : w∈T) : 1≤(C w).card := by
    obtain ⟨p,pc,pe,_⟩ := tagPartner ho wm
    have pt : p∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pe ▸ (Finset.mem_filter.mp wm).2⟩
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) pt,pe ▸ (ho p).1⟩⟩
  have tb := Finset.sum_le_sum (s:=T) tg
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at tb
  have eq := Finset.sum_sdiff (taggedInCore ho pref c) (f:=fun w => (C w).card)
  change (∑w∈U,(C w).card)+(∑w∈T,(C w).card)=(∑w∈D,(C w).card) at eq
  have ts : T.card=(paired f).card := taggedCount ho c
  change 2*(paired f).card≤∑w∈D,(C w).card
  omega

theorem wideLaneMass (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (wide : ∀s∈activePool K f c,3≤(sector K c s).card) :
    (∑w∈core K.A K.B c,(coreClients K f (!c) w).card)≤∑s∈activePool K f c,(Split.clients K f c s).card := by
  classical
  let R := activePool K f c
  have mass := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).2
  apply mass.trans (Finset.sum_le_sum ?_)
  intro s sm
  have width := wide s sm
  let C := Split.clients K f c s
  have one (p) (pm : p∈C) : (Split.targets K f c s p).card≤1 := by
    have hit : p∈sector K c s := (Finset.mem_filter.mp pm).2.1
    have er := Finset.card_erase_add_one hit
    exact Split.targetsSmall K f c s p (by omega)
  have lim := incidenceCap C (fun p => (Split.targets K f c s p).card) 1 one
  simpa only [C,Split.incidences,Finset.card_sigma,Nat.mul_one] using lim

structure TenPool (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  frame : SmallFrame K f c
  five : (activePool K f c).card=5
  idle : OperandId 20
  member : idle∈activePool K f c
  empty : (Split.clients K f c idle).card=0
  width : 3≤(sector K c idle).card
  narrow : 7≤(paired f).card → ∃t∈activePool K f c, t≠idle ∧ (sector K c t).card≤2

theorem tenEightPool (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=8) : Nonempty (TenPool K f c) := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  let cost (s) := 2*w s+3*n s
  let D := core K.A K.B c
  let M := ∑x∈D,(coreClients K f (!c) x).card
  have six := allAtLeastSix K ho pref
  have one := (witnessSizeBounds K ho pref c).2.2.1 b (by omega)
  obtain ⟨j,js⟩ := Finset.card_eq_one.mp one
  have jm : j∈pureSigns K f (!c) := js ▸ Finset.mem_singleton_self j
  have broad : core K.A K.B (!c)⊆sector K (!c) j := by simpa only [js,Finset.singleton_biUnion] using pureCovers K ho (!c)
  have fr : SmallFrame K f c := ⟨j,js,broad.trans Finset.inter_subset_left,pureSubsetFree jm⟩
  have sz := poolSizeBound K ho pref c
  have trade := productivePoolBudget K ho pref c
  have five : R.card=5 := by change _≤(R.card-1)*3 ∨ _≤15*R.card at trade; change R.card+_+2≤_ at sz; omega
  have cap (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  have load : D.card≤∑s∈R,n s := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have edge : 21≤∑s∈R,w s := witnessBudget K ho pref c
  have row (wid : ∀s∈R,3≤(sector K c s).card) : 2*(paired f).card≤∑s∈R,n s :=
    (tagMass K ho pref (fun _ tag => widePoolTagBackup K ho pref tight six b fr (fun t tm => (by have := wid t tm; omega)) tag)).trans
      (wideLaneMass K ho pref wid)
  have inc (s) : Split.clients K f c s ⊆ sector K c s := fun _ h => (Finset.mem_filter.mp h).2.1
  have pair (s) : w s≤(sector K c s).card.choose 2 := (Finset.card_le_card Finset.inter_subset_left).trans (pairBudget _)
  have small (s) (h : (sector K c s).card≤2) : w s≤1 := (pair s).trans (Nat.choose_le_choose 2 h)
  have exist : ∃s∈R,n s=0 := by
    by_contra! all
    have costCap (s) (sm : s∈R) : cost s≤15 := clientWitnessTrade K ho (Nat.pos_of_ne_zero (all s sm))
    have sum := incidenceCap R cost 15 costCap
    have eq : (∑s∈R,cost s)=2*(∑s∈R,w s)+3*(∑s∈R,n s) := by simp only [cost,Finset.sum_add_distrib,←Finset.mul_sum]
    have wide (s) (sm : s∈R) : 3≤(sector K c s).card := by
      by_contra! narrow
      have lw := small s (by omega)
      have ns : n s≤2 := (Finset.card_le_card (inc s)).trans (by omega)
      have drop := oneDefect R cost 15 costCap sm
      change _≤(R.card-1)*15+(2*w s+3*n s) at drop
      change D.card=10 at a; omega
    have := row wide; omega
  obtain ⟨z,zm,z0⟩ := exist
  have total := oneDefect R n 3 cap zm
  have ze := Finset.card_erase_add_one zm
  have zw : 3≤(sector K c z).card := by
    by_contra! narrow
    have wz := small z (by omega)
    have capRest (s) (sm : s∈R.erase z) : cost s≤15 := by
      obtain ⟨ne,sr⟩ := Finset.mem_erase.mp sm
      have def2 := twoDefects R n 3 cap zm sr ne
      have pos : 0<n s := by change D.card=10 at a; omega
      exact clientWitnessTrade K ho pos
    have lim := incidenceCap (R.erase z) cost 15 capRest
    have ce := Finset.sum_erase_add R cost zm
    have eq : (∑s∈R,cost s)=2*(∑s∈R,w s)+3*(∑s∈R,n s) := by simp only [cost,Finset.sum_add_distrib,←Finset.mul_sum]
    change _+ (2*w z+3*n z)=_ at ce
    change D.card=10 at a; omega
  refine ⟨⟨fr,five,z,zm,z0,zw,?_⟩⟩
  intro seven
  by_contra! no
  have all (s) (sm : s∈R) : 3≤(sector K c s).card := by
    by_cases e : s=z
    · exact e ▸ zw
    · have := no s sm e; omega
  have := row all; omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.tenEightPool

import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightPencilPool
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
set_option maxHeartbeats 1500000
/-- Two sectors of width at most one cannot meet both the client and the edge demand. -/
theorem oneThinInFive (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (big : 9≤(core K.A K.B c).card) (few : (activePool K f c).card≤5) :
    ((activePool K f c).filter fun s => (sector K c s).card≤1).card≤1 := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  let cost (s) := 2*w s+3*n s
  have dem : (core K.A K.B c).card≤∑s∈R,n s := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have edge : 21≤∑s∈R,w s := witnessBudget K ho pref c
  have eq : (∑s∈R,cost s)=2*(∑s∈R,w s)+3*(∑s∈R,n s) := by simp only [cost,Finset.sum_add_distrib,←Finset.mul_sum]
  have cap (s) : n s≤3 := Split.clientsCapacity K ho c s
  have bounds {s} (thin : (sector K c s).card≤1) : n s≤1 ∧ cost s≤3 := by
    have ns := (Finset.card_le_card (show Split.clients K f c s⊆sector K c s from fun _ h => (Finset.mem_filter.mp h).2.1)).trans thin
    have ws := (Finset.card_le_card (Finset.inter_subset_left : edgeWitness K c s⊆doubleCenters (sector K c s))).trans (pairBudget _)
    have zero := Nat.choose_le_choose 2 thin
    change w s≤_ at ws
    change n s≤1 ∧ 2*w s+3*n s≤3
    change n s≤1 at ns
    have : (1:Nat).choose 2=0 := by decide
    omega
  apply Finset.card_le_one.mpr
  intro s sm t tm
  by_contra st
  obtain ⟨sr,sw⟩ := Finset.mem_filter.mp sm
  obtain ⟨tr,tw⟩ := Finset.mem_filter.mp tm
  have ss := bounds sw
  have tt := bounds tw
  let H := (R.erase s).erase t
  have th : t∈R.erase s := Finset.mem_erase.mpr ⟨Ne.symm st,tr⟩
  have cr := Finset.card_erase_add_one (show s∈R from sr)
  have ch := Finset.card_erase_add_one th
  change H.card+1=(R.erase s).card at ch
  change R.card≤5 at few
  have re (g : OperandId 20→Nat) : (∑u∈H,g u)+g t+g s=∑u∈R,g u := by
    rw [show H=(R.erase s).erase t from rfl,Finset.sum_erase_add _ _ th,Finset.sum_erase_add _ _ sr]
  by_cases all : ∀u∈H,0<n u
  · have ub := incidenceCap H cost 15 (fun u um => clientWitnessTrade K ho (all u um))
    have r := re cost
    omega
  · push_neg at all
    obtain ⟨u,um,uz⟩ := all
    have small := oneDefect H n 3 (fun i _ => cap i) um
    have r := re n
    omega

structure NineFourPool (K : Candidate) (f : V→OperandId 20) (c : Bool) where
  four : (activePool K f c).card=4
  idle : OperandId 20
  member : idle∈activePool K f c
  empty : (Split.clients K f c idle).card=0
  other : ∀s∈activePool K f c,s≠idle → (Split.clients K f c s).card=3
  wide : ∀s∈activePool K f c,3≤(sector K c s).card
  witnesses : 12≤(edgeWitness K c idle).card

theorem nineFour (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (few : (activePool K f c).card≤4) :
    Nonempty (NineFourPool K f c) := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  have dem : 9≤∑s∈R,n s := a ▸ (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have edge : 21≤∑s∈R,w s := witnessBudget K ho pref c
  have cap (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  change R.card≤4 at few
  have ex : ∃s∈R,n s=0 := by
    by_contra! pos
    have lim := incidenceCap R (fun s => 2*w s+3*n s) 15 (fun s sm => clientWitnessTrade K ho (Nat.pos_of_ne_zero (pos s sm)))
    simp only [Finset.sum_add_distrib,←Finset.mul_sum] at lim
    omega
  obtain ⟨z,zm,z0⟩ := ex
  have total := oneDefect R n 3 cap zm
  have four : R.card=4 := by omega
  have full (s) (sm : s∈R) (ne : s≠z) : n s=3 := by have t := twoDefects R n 3 cap zm sm ne; have := cap s sm; omega
  have rest := incidenceCap (R.erase z) w 3 (fun s sm => by
    obtain ⟨nz,sr⟩ := Finset.mem_erase.mp sm
    have ns := full s sr nz
    exact (Finset.card_le_card Finset.inter_subset_left).trans (twoRouteCenters K f (by change 2≤n s; omega)))
  have count := Finset.card_erase_add_one zm
  have sum := Finset.sum_erase_add R w zm
  have high : 12≤w z := by omega
  refine ⟨⟨four,z,zm,z0,full,?_,high⟩⟩
  intro s sm
  by_cases eq : s=z
  · subst s
    have wz := (Finset.card_le_card (Finset.inter_subset_left : edgeWitness K c z⊆doubleCenters (sector K c z))).trans (pairBudget _)
    by_contra! small
    have lim := Nat.choose_le_choose 2 (show (sector K c z).card≤2 by omega)
    change w z≤_ at wz
    have : (2:Nat).choose 2=1 := by decide
    omega
  · have sub : Split.clients K f c s⊆sector K c s := fun _ h => (Finset.mem_filter.mp h).2.1
    have cmp := Finset.card_le_card sub
    change n s≤_ at cmp
    have := full s sm eq
    omega

theorem nineFourOwnerMass (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (F : NineFourPool K f c) :
    (∑u∈core K.A K.B c \ tagged f c,(coreClients K f (!c) u).card)+(paired f).card≤9 := by
  classical
  let C := coreClients K f (!c)
  let T := tagged f c
  let D := core K.A K.B c
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have tag (u) (um : u∈T) : 1≤(C u).card := by
    obtain ⟨p,pc,pe,_⟩ := tagPartner ho um
    have pt : p∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pe ▸ (Finset.mem_filter.mp um).2⟩
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) pt,pe ▸ (ho p).1⟩⟩
  have lb := Finset.sum_le_sum (s:=T) tag
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at lb
  have ts : T.card=(paired f).card := taggedCount ho c
  have split := Finset.sum_sdiff (taggedInCore ho pref c) (f:=fun u => (C u).card)
  change (∑u∈D\T,(C u).card)+(∑u∈T,(C u).card)=∑u∈D,(C u).card at split
  have mass : (∑u∈D,(C u).card)≤∑s∈R,n s := wideLaneMass K ho pref F.wide
  have bound := oneDefect R n 3 (fun s _ => Split.clientsCapacity K ho c s) F.member
  have four : R.card=4 := F.four
  have z : n F.idle=0 := F.empty
  change (∑u∈D\T,(C u).card)+_≤9
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.oneThinInFive
#print axioms Cached8101.Restricted.nineFour
#print axioms Cached8101.Restricted.nineFourOwnerMass

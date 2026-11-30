import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NinePool
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
set_option maxHeartbeats 1200000
noncomputable def routesAt (K : Candidate) (f : V→OperandId 20) (c : Bool) (p : V) :=
  (activePool K f c).filter fun s => p∈Split.clients K f c s

theorem routeTotal (K : Candidate) (f : V→OperandId 20) (c : Bool) :
    (∑p∈core K.A K.B c,(routesAt K f c p).card)=∑s∈activePool K f c,(Split.clients K f c s).card := by
  classical
  let D := core K.A K.B c
  let L := Split.clients K f c
  have cols : (∑p∈D,(routesAt K f c p).card)=∑s∈activePool K f c,(D.filter fun p => p∈L s).card := by
    simp only [routesAt,Finset.card_filter,L]; exact Finset.sum_comm
  have eq (s) : (D.filter fun p => p∈L s)=L s := Finset.ext (fun p => ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩)
  simp only [eq] at cols
  exact cols

theorem oneRouteAt (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (sat : (∑s∈activePool K f c,(Split.clients K f c s).card)≤(core K.A K.B c).card) {p} (pd : p∈core K.A K.B c) :
    (routesAt K f c p).card=1 := by
  classical
  let D := core K.A K.B c
  let d (q) := (routesAt K f c q).card
  have pos (q) (qd : q∈D) : 1≤d q := by
    obtain ⟨s,sm,qm⟩ := Finset.mem_biUnion.mp (Split.routedCover K ho pref c qd)
    exact Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp sm).1,qm⟩⟩
  have total : (∑q∈D,d q)≤D.card := (routeTotal K f c).trans_le sat
  have lo := pos _ pd
  change d p=1
  by_contra ne
  have twice {q} (h : q∈({p} : Finset V)) : 2≤d q := Finset.mem_singleton.mp h ▸ (by omega : 2≤d p)
  have bad := extraLaneCharge D {p} d (Finset.singleton_subset_iff.mpr pd) pos (fun _ h => twice h)
  simp only [Finset.card_singleton] at bad
  omega

theorem singleTargetBound (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p}
    (pd : p∈core K.A K.B c) (one : (routesAt K f c p).card=1)
    (width : ∀s∈routesAt K f c p,3≤(sector K c s).card) : (coreClients K f (!c) p).card≤1 := by
  classical
  obtain ⟨s,only⟩ := Finset.card_eq_one.mp one
  have sr : s∈routesAt K f c p := only ▸ Finset.mem_singleton_self _
  have sub : coreClients K f (!c) p ⊆ Split.targets K f c s p := by
    intro y ym
    have entry : (Sigma.mk p y)∈(core K.A K.B c).sigma (coreClients K f (!c)) := Finset.mem_sigma.mpr ⟨pd,ym⟩
    have pair := Split.allTargetsRoute K ho pref c entry
    obtain ⟨t,tm,inc⟩ := Finset.mem_biUnion.mp pair
    obtain ⟨pc,hit⟩ := Finset.mem_sigma.mp inc
    have tr : t∈routesAt K f c p := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp tm).1,pc⟩
    exact Finset.mem_singleton.mp (only ▸ tr) ▸ hit
  have ps : p∈sector K c s := (Finset.mem_filter.mp (Finset.mem_filter.mp sr).2).2.1
  have er := Finset.card_erase_add_one ps
  have w := width s sr
  exact (Finset.card_le_card sub).trans (Split.targetsSmall K f c s p (by omega))

theorem nineFourIndividual (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (F : NineFourPool K f c) {p} (pd : p∈core K.A K.B c) :
    (coreClients K f (!c) p).card≤1 := by
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have zero : n F.idle=0 := F.empty
  have four : R.card=4 := F.four
  have sum := oneDefect R n 3 (fun s _ => Split.clientsCapacity K ho c s) F.member
  apply singleTargetBound K ho pref pd (oneRouteAt K ho pref (by change (∑s∈R,n s)≤_; omega) pd)
  exact fun s sm => F.wide s (Finset.mem_filter.mp sm).1

/-- If a ten-point pool contains a singleton sector, every other core vertex has
only one routing label, of width at least three. -/
theorem tenThinRigidity (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=10) (T : TenPool K f c) {s} (sm : s∈activePool K f c)
    (narrow : (sector K c s).card≤1) :
    ∃u∈core K.A K.B c,sector K c s={u} ∧
      (∀t∈activePool K f c,t≠s → 3≤(sector K c t).card) ∧
      ∀p∈core K.A K.B c,p≠u → (coreClients K f (!c) p).card≤1 := by
  classical
  let R := activePool K f c
  let n (t) := (Split.clients K f c t).card
  have five : R.card=5 := T.five
  have z : n T.idle=0 := T.empty
  have ne : s≠T.idle := fun e => by have large := T.width; rw [e] at narrow; omega
  have sub (t) : Split.clients K f c t⊆sector K c t := fun _ pm => (Finset.mem_filter.mp pm).2.1
  have thin : n s≤1 := (Finset.card_le_card (sub s)).trans narrow
  have dem : (core K.A K.B c).card≤∑t∈R,n t := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have cap (t) (_ : t∈R) : n t≤3 := Split.clientsCapacity K ho c t
  have lim := twoDefects R n 3 cap T.member sm ne
  have sat : (∑t∈R,n t)≤(core K.A K.B c).card := by omega
  obtain ⟨u,uc⟩ := Finset.card_pos.mp (show 0<n s by omega)
  have ud := (Finset.mem_filter.mp uc).1
  have us := sub s uc
  have only := Finset.eq_singleton_iff_unique_mem.mpr ⟨us,fun _ pm => Finset.card_le_one.mp narrow _ pm _ us⟩
  let H := R.erase T.idle
  have sr : s∈H := Finset.mem_erase.mpr ⟨ne,sm⟩
  have sz := Finset.card_erase_add_one T.member
  have sz' := Finset.sum_erase_add R n T.member
  change H.card+1=R.card at sz
  change (∑t∈H,n t)+n T.idle=∑t∈R,n t at sz'
  have wide (t) (tm : t∈R) (ts : t≠s) : 3≤(sector K c t).card := by
    by_cases eq : t=T.idle
    · exact eq ▸ T.width
    · have tr : t∈H := Finset.mem_erase.mpr ⟨eq,tm⟩
      have bound := twoDefects H n 3 (fun i im => cap i (Finset.mem_erase.mp im).2) sr tr ts
      have cnt := Finset.card_le_card (sub t)
      change n t≤_ at cnt
      omega
  refine ⟨u,ud,only,wide,?_⟩
  intro p pd pu
  apply singleTargetBound K ho pref pd (oneRouteAt K ho pref sat pd)
  intro t tm
  have hit := sub t (Finset.mem_filter.mp tm).2
  exact wide t (Finset.mem_filter.mp tm).1 (fun e => pu (Finset.mem_singleton.mp (only ▸ e ▸ hit)))
end Cached8101.Restricted
#print axioms Cached8101.Restricted.nineFourIndividual
#print axioms Cached8101.Restricted.tenThinRigidity

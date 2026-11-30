import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenEightIncidences
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
structure PeerPair (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  u : V
  v : V
  apart : u≠v
  first : u∈core K.A K.B c \ tagged f c
  second : v∈core K.A K.B c \ tagged f c
  pencilU : coreClients K f (!c) u ⊆ near v
  pencilV : coreClients K f (!c) v ⊆ near u
  sizeU : (coreClients K f (!c) u).card≤3
  sizeV : (coreClients K f (!c) v).card≤3
  thin : ∀ w∈core K.A K.B c,w≠u → w≠v → (coreClients K f (!c) w).card≤1

theorem sevenPeerPair (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : (paired f).card=7)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) (L : ElevenLoads K f c) :
    Nonempty (PeerPair K f c) := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let U := D\T
  let C := coreClients K f (!c)
  let P := pencilDestinations K f c
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let i (s) := (Split.incidences K f c s).card
  have sz : U.card=4 := by
    rw [show U=D\T by rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref c),show D.card=11 from a,show T.card=7 from (taggedCount ho c).trans seven]
  have cover : tagged f (!c) ⊆ U.biUnion C := by
    intro p pt
    have pos := taggedBackupRequired K ho pref tight (by omega) b L pt
    obtain ⟨w,wm⟩ := Finset.card_pos.mp pos
    obtain ⟨extra,meet⟩ := Finset.mem_filter.mp wm
    exact Finset.mem_biUnion.mpr ⟨w,by simpa only [extraOwners,Bool.not_not] using extra,Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) pt,meet⟩⟩
  have low : 7≤∑w∈U,(C w).card := ((taggedCount ho (!c)).trans seven) ▸ (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have tg (w) (wm : w∈T) : 1≤(C w).card := by
    obtain ⟨p,pc,pe,_⟩ := tagPartner ho wm
    have pt : p∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pe ▸ (Finset.mem_filter.mp wm).2⟩
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) pt,pe ▸ (ho p).1⟩⟩
  have tl := Finset.sum_le_sum (s:=T) tg
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at tl
  have ht : T.card=7 := (taggedCount ho c).trans seven
  have parts := Finset.sum_sdiff (show T⊆D from taggedInCore ho pref c) (f:=fun w => (C w).card)
  change (∑w∈U,(C w).card)+_= _ at parts
  have mass := (liftedDemand K ho pref c (Finset.Subset.rfl : P⊆P)).2
  change (∑w∈D,(C w).card)≤∑t∈P,i t at mass
  have sub : P⊆R := Finset.filter_subset _ _
  have inc (s) : Split.clients K f c s ⊆ sector K c s := fun _ h => (Finset.mem_filter.mp h).2.1
  have cap (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  have n0 : n L.idle=0 := L.empty
  have total := oneDefect R n 3 cap L.member
  have rc : R.card=5 := L.five
  have pn := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=n) (fun _ _ _ => Nat.zero_le _)
  have oneTarget {s p} (pc : p∈Split.clients K f c s) (big : 3≤n s) : (Split.targets K f c s p).card≤1 := by
    apply Split.targetsSmall
    have er := Finset.card_erase_add_one (inc s pc)
    have le := Finset.card_le_card (inc s)
    change 3≤(Split.clients K f c s).card at big
    omega
  have someTwo : ∃ s∈P,n s=2 := by
    by_contra! none
    have capI (s) (sm : s∈P) : i s≤n s := by
      by_cases eq : s=L.idle
      · subst s; simp only [i,n,Split.incidences,Finset.card_eq_zero.mp L.empty,Finset.card_sigma,Finset.sum_empty,Finset.card_empty,le_rfl]
      have two : 2≤n s := L.others s (sub sm) eq
      have three : 3≤n s := by have := none s sm; omega
      have lim := incidenceCap (Split.clients K f c s) (fun p => (Split.targets K f c s p).card) 1 (fun p pm => oneTarget pm three)
      simpa only [i,Split.incidences,Finset.card_sigma,n,Nat.mul_one] using lim
    have bound := Finset.sum_le_sum capI
    omega
  obtain ⟨s,sp,nt⟩ := someTwo
  have ne : s≠L.idle := fun h => by subst s; omega
  have all := twoDefects R n 3 cap L.member (sub sp) ne
  have uniq {w} (wm : w∈D) : (Split.lanes K f c w).card≤1 := Split.uniqueOfNoSurplus K ho pref (by change (∑t∈P,n t)≤_; omega) wm
  obtain ⟨u,up,v,vp,uv⟩ := Finset.one_lt_card.mp (show 1<(Split.clients K f c s).card by change 1<n s; omega)
  have pencil {u v : V} (up : u∈Split.clients K f c s) (vp : v∈Split.clients K f c s) (ne : u≠v) : C u⊆near v := by
    have on := Split.allOnUniqueLane K ho pref (Split.memLanes.mpr ⟨sp,up⟩) (uniq (Finset.mem_filter.mp up).1)
    intro q qm
    exact near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp (on qm)).2 (Finset.mem_erase.mpr ⟨ne.symm,inc s vp⟩))).symm
  have pu := pencil up vp uv
  have pv := pencil vp up uv.symm
  have rest := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  rw [taggedCount ho,seven,b] at rest
  have su := widePeerBound K ho pref L (by omega) uv (Finset.Subset.rfl : C u ⊆ coreClients K f (!c) u) pu pv
  have sv := widePeerBound K ho pref L (by omega) uv.symm (Finset.Subset.rfl : C v ⊆ coreClients K f (!c) v) pv pu
  have thin (w) (wm : w∈D) (wu : w≠u) (wv : w≠v) : (C w).card≤1 := by
    obtain ⟨t,tp,wt⟩ := routedMember K ho pref wm
    have ts : t≠s := by
      intro e
      have incl : ({u,v,w}:Finset V)⊆Split.clients K f c s := by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨up,vp,e ▸ wt⟩
      have z := Finset.card_le_card incl
      simp only [Finset.card_insert_of_notMem (by simp [uv,wu.symm] : u∉({v,w}:Finset V)),Finset.card_pair wv.symm] at z
      change (Split.clients K f c s).card=2 at nt; omega
    have ni : 0<n t := Finset.card_pos.mpr ⟨w,wt⟩
    have nonzero : t≠L.idle := fun e => by subst t; omega
    have other := twoDefects (R.erase L.idle) n 3 (fun x xm => cap x (Finset.mem_erase.mp xm).2)
      (Finset.mem_erase.mpr ⟨ne,sub sp⟩) (Finset.mem_erase.mpr ⟨nonzero,sub tp⟩) ts
    have e := Finset.sum_erase_add R n L.member
    have er := Finset.card_erase_add_one L.member
    change (R.erase L.idle).card+1=R.card at er
    have demand := (liftedDemand K ho pref c (Finset.Subset.rfl : P⊆P)).1
    change _≤∑t∈P,n t at demand
    have high : 3≤n t := by omega
    have on := Split.allOnUniqueLane K ho pref (Split.memLanes.mpr ⟨tp,wt⟩) (uniq wm)
    exact (Finset.card_le_card on).trans (oneTarget wt high)
  have required (x y : V) (maxY : (C y).card≤3) (limit : ∀w∈U,w≠x → w≠y → (C w).card≤1) : x∈U := by
    by_contra no
    have capU := incidenceCap (U.erase y) (fun w => (C w).card) 1
      (fun w wm => limit w (Finset.mem_erase.mp wm).2 (fun eq => no (eq ▸ (Finset.mem_erase.mp wm).2)) (Finset.mem_erase.mp wm).1)
    by_cases ym : y∈U
    · have er := Finset.card_erase_add_one ym
      have z := Finset.sum_erase_add U (fun w => (C w).card) ym; omega
    · rw [Finset.erase_eq_of_notMem ym] at capU; omega
  exact ⟨⟨u,v,uv,required u v sv (fun w wm => thin w (Finset.mem_sdiff.mp wm).1),
    required v u su (fun w wm wv wu => thin w (Finset.mem_sdiff.mp wm).1 wu wv),pu,pv,su,sv,thin⟩⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sevenPeerPair

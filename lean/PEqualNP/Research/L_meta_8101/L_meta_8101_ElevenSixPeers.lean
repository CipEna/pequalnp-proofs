import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenEightIncidences
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
structure SixPeers (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  u : V
  v : V
  apart : u≠v
  first : u∈core K.A K.B c \ tagged f c
  second : v∈core K.A K.B c \ tagged f c
  sizeU : (coreClients K f (!c) u).card≤3
  sizeV : (coreClients K f (!c) v).card≤3
  thin : ∀ w∈core K.A K.B c \ tagged f c,w≠u → w≠v → (coreClients K f (!c) w).card≤1
  alternative : (coreClients K f (!c) v).card≤1 ∨
    (coreClients K f (!c) u⊆near v ∧ coreClients K f (!c) v⊆near u)

set_option maxHeartbeats 700000 in
theorem sixPeers (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (six : (paired f).card=6) {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8) (L : ElevenLoads K f c) :
    Nonempty (SixPeers K f c) := by
  classical
  let D := core K.A K.B c
  let U := D\tagged f c
  let C := coreClients K f (!c)
  let P := pencilDestinations K f c
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let lanes (w) := (Split.lanes K f c w).card
  have us : U.card=5 := by rw [show U=D\tagged f c from rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref c),show D.card=11 from a,taggedCount ho,six]
  have single (cap : ∀w∈U,(C w).card≤3) (apart : ∀x∈U,∀y∈U,x≠y → 2≤(C x).card → (C y).card≤1) :
      Nonempty (SixPeers K f c) := by
    have choose : ∃x∈U,∀w∈U,w≠x → (C w).card≤1 := by
      by_cases any : ∃x∈U,2≤(C x).card
      · obtain ⟨x,xm,xx⟩ := any
        exact ⟨x,xm,fun w wm ne => apart x xm w wm ne.symm xx⟩
      · push Not at any
        obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<U.card by omega)
        exact ⟨x,xm,fun w wm _ => Nat.le_of_lt_succ (any w wm)⟩
    obtain ⟨x,xm,ex⟩ := choose
    have er := Finset.card_erase_add_one xm
    obtain ⟨y,ym⟩ := Finset.card_pos.mp (show 0<(U.erase x).card by omega)
    obtain ⟨yx,yu⟩ := Finset.mem_erase.mp ym
    exact ⟨⟨x,y,yx.symm,xm,yu,cap x xm,cap y yu,fun w wm wx _ => ex w wm wx,.inl (ex y yu yx)⟩⟩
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
  by_cases someTwo : ∃s∈P,n s=2
  case neg =>
    have all (w) (wm : w∈D) : (C w).card≤lanes w := by
      let T := Split.lanes K f c w
      let Y (s) := Split.targets K f c s w
      have cov : C w⊆T.biUnion Y := by
        intro y ym
        have pair : Sigma.mk w y ∈ (core K.A K.B c).sigma (coreClients K f (!c)) := Finset.mem_sigma.mpr ⟨wm,ym⟩
        have h := Split.allTargetsRoute K ho pref c pair
        obtain ⟨s,sp,si⟩ := Finset.mem_biUnion.mp h
        obtain ⟨wc,wy⟩ := Finset.mem_sigma.mp si
        exact Finset.mem_biUnion.mpr ⟨s,Split.memLanes.mpr ⟨sp,wc⟩,wy⟩
      have per (s) (sm : s∈T) : (Y s).card≤1 := by
        obtain ⟨sp,ws⟩ := Split.memLanes.mp sm
        have pos : 0<n s := Finset.card_pos.mpr ⟨w,ws⟩
        have two : 2≤n s := L.others s (sub sp) (fun e => by subst s; omega)
        have ne : n s≠2 := fun h => someTwo ⟨s,sp,h⟩
        exact oneTarget ws (by omega)
      simpa only [Nat.mul_one] using (Finset.card_le_card cov).trans (Finset.card_biUnion_le_card_mul T Y 1 per)
    have lim := Split.lanesCount K f c
    change (∑w∈D,lanes w)=(∑s∈P,n s) at lim
    have heavy {x y} (xm : x∈D) (ym : y∈D) (xy : x≠y) (x2 : 2≤lanes x) (y2 : 2≤lanes y) : False := by
      have ee := Finset.sum_erase_add D lanes xm
      have yy := Finset.sum_erase_add (D.erase x) lanes (Finset.mem_erase.mpr ⟨xy.symm,ym⟩)
      have ex := Finset.card_erase_add_one xm
      have ey := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨xy.symm,ym⟩)
      have low := Finset.sum_le_sum (s:=(D.erase x).erase y) (f:=fun _ => 1) (g:=lanes)
        (fun w wm => Split.lanesPos K ho pref (Finset.mem_erase.mp (Finset.mem_erase.mp wm).2).2)
      simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at low
      change D.card=11 at a; omega
    apply single
    · intro w wu
      have wm := (Finset.mem_sdiff.mp wu).1
      have er := Finset.card_erase_add_one wm
      have se := Finset.sum_erase_add D lanes wm
      have low := Finset.sum_le_sum (s:=D.erase w) (f:=fun _ => 1) (g:=lanes) (fun x xm => Split.lanesPos K ho pref (Finset.mem_erase.mp xm).2)
      simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at low
      have := all w wm
      change D.card=11 at a; omega
    · intro x xu y yu xy x2
      by_contra! y2
      exact heavy (Finset.mem_sdiff.mp xu).1 (Finset.mem_sdiff.mp yu).1 xy (x2.trans (all x (Finset.mem_sdiff.mp xu).1)) (Nat.succ_le_of_lt y2 |>.trans (all y (Finset.mem_sdiff.mp yu).1))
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
  rw [taggedCount ho,six,b] at rest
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
  by_cases both : u∈U ∧ v∈U
  · exact ⟨⟨u,v,uv,both.1,both.2,su,sv,fun w wm => thin w (Finset.mem_sdiff.mp wm).1,.inr ⟨pu,pv⟩⟩⟩
  apply single
  · intro w wm
    by_cases wu : w=u
    · exact wu ▸ su
    by_cases wv : w=v
    · exact wv ▸ sv
    exact (thin w (Finset.mem_sdiff.mp wm).1 wu wv).trans (by decide)
  · intro x xm y ym xy x2
    have special (w) (wm : w∈U) (w2 : 2≤(C w).card) : w=u ∨ w=v := by
      by_contra! no
      have := thin w (Finset.mem_sdiff.mp wm).1 no.1 no.2; omega
    by_contra! y2
    rcases special x xm x2 with ux|vx <;> rcases special y ym y2 with uy|vy
    · exact xy (ux.trans uy.symm)
    · exact both ⟨ux ▸ xm,vy ▸ ym⟩
    · exact both ⟨uy ▸ ym,vx ▸ xm⟩
    · exact xy (vx.trans vy.symm)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sixPeers

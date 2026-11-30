import PEqualNP.Research.L_meta_8101.L_meta_8101_P15RestrictedDemand
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Mode
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h)
open Restricted (omissions omissionPencil)
open BlockBudget (actual Allowed)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 1100000
noncomputable abbrev tagMarkers (K:Candidate) (f:V→OperandId 20) (c:Bool) (s:OperandId 20):=(tagOmit K f c s).card
theorem disjointMarkers {K f c s} (ho:∀v,Owns K.A K.B v (f v)):
    h K f c s+tagMarkers K f c s≤(paired f).card:=by
  let H:=tagHeld K f c s;let O:=tagOmit K f c s
  have sub:H∪O⊆tagged f c:=Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have dis:Disjoint H O:=Finset.disjoint_left.mpr (fun _ a b=>hitNotOmit a b)
  have v:=Finset.card_le_card sub;rw [Finset.card_union_of_disjoint dis,taggedCount ho] at v;exact v

theorem markerSum (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (c):
    ∑s∈unpairedCoreSigns K f c,tagMarkers K f c s≤(actual K f c).y:=by
  classical
  let Y:=fringe K f (!c);let T:=tagged f c
  have col (y) (ym:y∈Y):color y=(!c):=(coreMem.mp (Finset.mem_sdiff.mp ym).1).1
  have inj:Set.InjOn f ↑Y:=fun p pm q qm eq=>sameOwnerInjective ho ((col p pm).trans (col q qm).symm) eq
  change (∑s∈Y.image f,tagMarkers K f c s)≤edges T Y;rw [Finset.sum_image inj]
  apply Finset.sum_le_sum;intro y ym
  apply Finset.card_le_card;intro q qm
  obtain ⟨qt,qo⟩:=Finset.mem_inter.mp qm
  exact Finset.mem_filter.mpr ⟨qt,omissionPencil (col y ym) (ho y).1 qo⟩

theorem noTagOmitIfBroad (K:Candidate) {f c s q} (qm:q∈tagOmit K f c s):
    h K f (!c) s≤degree (tagged f (!c)) q:=by
  apply Finset.card_le_card;intro p pm
  obtain ⟨pt,hold⟩:=Finset.mem_inter.mp pm
  have col:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have hit:=omissionPencil col hold (Finset.mem_inter.mp qm).2
  exact Finset.mem_filter.mpr ⟨pt,near_mem.mpr (near_mem.mp hit).symm⟩

theorem tagSums (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f):
    let k:=(paired f).card;let score:=fun s=>h K f c s*tagMarkers K f c s
    k*(k-1)≤(actual K f c).z+(∑s∈pureSigns K f c,score s)+(∑s∈mixed K f c,score s)+
      (k-1)*(actual K f c).y:=by
  classical
  let k:=(paired f).card;let score:=fun s=>h K f c s*tagMarkers K f c s
  obtain ⟨R⟩:=getProfile K ho pref c
  have v: k*(k-1)≤(actual K f c).z+∑s∈labelsAll K f c,score s:=(R.splitDemand ho pref).1
  rw [sumParts] at v
  have cap (s):score s≤(k-1)*tagMarkers K f c s:=by
    by_cases empty:tagMarkers K f c s=0
    · simp [score,empty]
    have size:=disjointMarkers (s:=s) (c:=c) ho
    exact Nat.mul_le_mul_right _ (by change h K f c s≤(paired f).card-1;omega)
  have t:=Finset.sum_le_sum (s:=unpairedCoreSigns K f c) (fun s _=>cap s)
  rw [←Finset.mul_sum] at t
  have u:=Nat.mul_le_mul_left (k-1) (markerSum K ho c)
  dsimp only;change k*(k-1)≤_+(∑s∈pureSigns K f c,score s)+(∑s∈mixed K f c,score s)+(k-1)*(actual K f c).y
  omega

theorem onePureTagScore (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (one:(pureSigns K f c).card=1): (∑s∈pureSigns K f c,h K f c s*tagMarkers K f c s)=0:=by
  obtain ⟨s,eq⟩:=Finset.card_eq_one.mp one
  have empty:tagOmit K f c s=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro q qm
    obtain ⟨qt,om⟩:=Finset.mem_inter.mp qm
    obtain ⟨j,jm,_,holds⟩:=corePureSign K ho (taggedInCore ho pref c qt)
    obtain rfl:=Finset.mem_singleton.mp (eq ▸ jm)
    exact Restricted.omissionAbsent om (Finset.mem_inter.mp holds).1
  rw [eq,Finset.sum_singleton];simp [tagMarkers,empty]

theorem thinTagScore (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v))
    (ok:Allowed K f c 1): (∑s∈mixed K f c,h K f c s*tagMarkers K f c s)≤
        (mixed K f c).card*((paired f).card-1):=by
  classical
  have per (s) (sm:s∈mixed K f c):h K f c s*tagMarkers K f c s≤(paired f).card-1:=by
    by_cases ze:h K f c s=0
    · simp [ze]
    have cap:tagMarkers K f c s≤1:=(Finset.card_le_card Finset.inter_subset_right).trans ((ok s sm).2 (Nat.pos_of_ne_zero ze))
    have b:=disjointMarkers (c:=c) (s:=s) ho
    rcases (show tagMarkers K f c s=0 ∨ tagMarkers K f c s=1 by omega) with eq|eq <;> rw [eq] <;> simp <;> omega
  have z:=Finset.sum_le_sum per
  simpa only [Finset.sum_const,smul_eq_mul] using z

theorem uniqueTagCut (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (one:(pureSigns K f c).card=1) (thin:Allowed K f c 1):
    let k:=(paired f).card; k*(k-1)≤(actual K f c).z+((mixed K f c).card+(actual K f c).y)*(k-1):=by
  have a:=tagSums K (c:=c) ho pref;dsimp only at a
  rw [onePureTagScore K ho pref one,Nat.add_zero] at a
  have b:=thinTagScore K ho thin
  dsimp only;rw [Nat.add_mul,Nat.mul_comm (actual K f c).y];omega
end Cached8101.Cross
#print axioms Cached8101.Cross.uniqueTagCut

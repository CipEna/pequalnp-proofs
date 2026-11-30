import PEqualNP.Research.L_meta_8101.L_meta_8101_P18CleanClasses
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ForcedArcs
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18OwnerDepth
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open FreeRoute (G)
open Six18 (fan fanCount fanMem fanGraph fanDisjoint graph graphMem graphCard dep)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1400000
noncomputable abbrev clean (K:Candidate) (f:V→OperandId 20) c:=clearOf (tagged f c) (fringe K f (!c))

theorem cleanUnion {K f c i j} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (two:freeFor K f c={i,j}):
    clean K f c=G K f c i∪G K f c j:=by
  ext p;constructor
  · intro pc;obtain ⟨pt,clear⟩:=Finset.mem_sdiff.mp pc
    have mem:p∈G K f c (F.label p):=Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨pt,F.holds p pt⟩,clear⟩
    have lab:F.label p∈({i,j}:Finset (OperandId 20)):=two.subset (F.labels p pt)
    rcases Finset.mem_insert.mp lab with li|lj
    · exact Finset.mem_union_left _ (li ▸ mem)
    · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp lj) ▸ mem)
  · intro h;rcases Finset.mem_union.mp h with m|m <;>
      exact Finset.mem_sdiff.mpr ⟨FreeRoute.taggedClearMem m,(Finset.mem_sdiff.mp m).2⟩

theorem dirtyCost {T B C:Finset V} (sub:C⊆T):(depth B T 1).card≤C.card+edges (T\C) B:=by
  classical
  have cover:depth B T 1⊆C∪depth B (T\C) 1:=by
    intro p pm;by_cases pc:p∈C
    · exact Finset.mem_union_left _ pc
    · obtain ⟨pt,pos⟩:=Finset.mem_filter.mp pm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨pt,pc⟩,pos⟩)
  have le:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have d:=threeDepths B (T\C);rw [symmetric B _] at d
  omega

theorem cleanEdges {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ij:i≠j):
    ce (F.t i) (FreeRoute.g K f c i)+ce (F.t j) (FreeRoute.g K f c j)≤edges (clean K f c) (tagged f (!c)):=by
  classical
  have incl (s):fan F s⊆graph (clean K f c) (tagged f (!c)):=by
    intro q qm
    have g: q.1∈G K f c s:=(fanMem.mp qm).choose_spec.2.1
    obtain ⟨xt,yt,adj⟩:=graphMem.mp (fanGraph F ho pref s qm)
    exact graphMem.mpr ⟨Finset.mem_sdiff.mpr ⟨xt,(Finset.mem_sdiff.mp g).2⟩,yt,adj⟩
  have bound:=(Finset.card_le_card (Finset.union_subset (incl i) (incl j))).trans (graphCard ..).le
  rw [Finset.card_union_of_disjoint (fanDisjoint F ij)] at bound
  exact (Nat.add_le_add (fanCount F i) (fanCount F j)).trans bound

theorem cardFour {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (k:(paired f).card=6) (two:freeFor K f c={i,j}) (y:(actual K f c).y=2) (cl:classes (back F i) (back F j)):
    (clean K f c).card=4:=by
  have miss:=missedCost (tagged f c) (fringe K f (!c))
  change (tagged f c).card≤(clean K f c).card+(actual K f c).y at miss
  rw [taggedCount ho,k,y] at miss
  have ub:(clean K f c).card≤(back F i).g+(back F j).g:=by rw [cleanUnion F two];exact Finset.card_union_le _ _
  rcases cl with ⟨a,b⟩|⟨b,a⟩|⟨a,b⟩ <;> rw [a,b] at ub <;> dsimp at ub <;> omega

theorem supportProfile {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ij:i≠j) (pair:pureSigns K f c={i,j}) (cl:classes (back F i) (back F j)):
    5≤dep f c 1 ∧ (back F i=⟨3,2,0⟩ → 6≤dep f c 1):=by
  have inc:=Bare16.firstLayer F ho pref;rw [pair,Finset.sum_pair ij] at inc
  change Bare16.metric 4 (back F i)+Bare16.metric 4 (back F j)≤dep f c 1 at inc
  rcases cl with ⟨a,b⟩|⟨b,a⟩|⟨a,b⟩ <;> rw [a,b] at inc <;> rw [a] <;> norm_num [Bare16.metric] at inc ⊢ <;> first
    |omega
    |exact ⟨by omega,by decide⟩
    |exact ⟨by omega,fun impossible=>by injection impossible <;> omega⟩

theorem reserve {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (k:(paired f).card=6) (ij:i≠j) (two:freeFor K f c={i,j})
    (y:(actual K f c).y=2) (cl:classes (back F i) (back F j)) :
    8+(depth (tagged f (!c)) (tagged f c) 1).card≤(actual K f c).z+4:=by
  let T:=tagged f c;let B:=tagged f (!c);let C:=clean K f c
  have ec:=cleanEdges ho pref F ij
  change ce (back F i).t (back F i).g+ce (back F j).t (back F j).g≤edges C B at ec
  have eight:8≤edges C B:=by
    rcases cl with ⟨a,b⟩|⟨b,a⟩|⟨a,b⟩ <;> rw [a,b] at ec <;> exact ec
  have sub:C⊆T:=Finset.sdiff_subset
  have split:=splitShore sub B
  have cost:=dirtyCost (B:=B) sub
  have cc:C.card=4:=cardFour ho F k two y cl
  change 8+(depth B T 1).card≤edges T B+4;omega

theorem tightTag {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (k:(paired f).card=6) (two:freeFor K f c={i,j}) (y:(actual K f c).y=2)
    (small:back F i=⟨3,1,0⟩) (big:back F j=⟨3,3,0⟩) (density:(actual K f c).z≤9)
    (positive:5≤(depth (tagged f (!c)) (tagged f c) 1).card):
    ∃q,G K f c i={q} ∧ degree (tagged f (!c)) q≤2:=by
  classical
  let T:=tagged f c;let B:=tagged f (!c);let C:=clean K f c;let H:=G K f c j
  obtain ⟨q,single⟩:=Finset.card_eq_one.mp (show (G K f c i).card=1 from congrArg Bare16.BRow.g small)
  have cc:C.card=4:=cardFour ho F k two y (Or.inl ⟨small,big⟩)
  have hc:H.card=3:=congrArg Bare16.BRow.g big
  have all:C=insert q H:=by rw [show C=G K f c i∪H from cleanUnion F two,single,Finset.singleton_union]
  have out:q∉H:=by intro qm;rw [all,Finset.insert_eq_of_mem qm] at cc;omega
  have incl:fan F j⊆graph H B:=by
    intro x xm;have it:=graphMem.mp (fanGraph F ho pref j xm)
    exact graphMem.mpr ⟨(fanMem.mp xm).choose_spec.2.1,it.2⟩
  have chain:=(fanCount F j).trans ((Finset.card_le_card incl).trans (graphCard H B).le)
  change ce (back F j).t (back F j).g≤edges H B at chain;rw [big] at chain
  have plus:edges C B=degree B q+edges H B:=by rw [all,symmetric (insert q H) B,symmetric H B];exact Finset.sum_insert out
  have sub:C⊆T:=Finset.sdiff_subset;have split:=splitShore sub B;have cost:=dirtyCost (B:=B) sub
  change edges T B≤9 at density
  change 5≤(depth B T 1).card at positive
  change 6≤edges H B at chain
  exact ⟨q,single,show degree B q≤2 by omega⟩
end Cached8101.Cross.BlockBudget.Fringe18

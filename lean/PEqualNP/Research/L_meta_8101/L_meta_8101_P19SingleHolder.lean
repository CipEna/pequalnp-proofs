import PEqualNP.Research.L_meta_8101.L_meta_8101_P19LocalComparisons
namespace Cached8101.Cross.Reserve19
open SixCore (core coreMem)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1450000

/-- When every tagged holder on an opposite fringe owner's sign is a primary client,
a tag holds at most one of those signs. -/
theorem uniqueOwner {K f c} (R:ProfileRoute K f c) (ho:∀p,Owns K.A K.B p (f p))
    (full:∀u∈unpairedCoreSigns K f c,h K f c u=R.n u) {p} (pt:p∈tagged f c):
    (ownersAt K f c p).card≤1:=by
  classical
  apply Finset.card_le_one.mpr;intro a am b bm
  have label (u) (um:u∈ownersAt K f c p):R.toPacking.label p=f u:=by
    obtain ⟨fr,held⟩:=Finset.mem_filter.mp um
    have goal:f u∈unpairedCoreSigns K f c:=Finset.mem_image_of_mem f fr
    have eq:R.toPacking.group (f u)=tagHeld K f c (f u):=
      Finset.eq_of_subset_of_card_le (R.groupInHeld _) (full _ goal).le
    have member:p∈R.toPacking.group (f u):=eq ▸ Finset.mem_inter.mpr ⟨pt,held⟩
    exact (Finset.mem_filter.mp member).2
  have side (u) (um:u∈ownersAt K f c p):color u=(!c):=
    (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp um).1).1).1
  exact sameOwnerInjective ho ((side a am).trans (side b bm).symm) ((label a am).symm.trans (label b bm))

theorem oneContact {K f c p i j d} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (pt:p∈tagged f c) (two:freeFor K f c={i,j})
    (absent:p∉vertices K.A K.B j) (few:(ownersAt K f c p).card≤1)
    (thin:∀u∈fringe K f (!c),degree (fringe K f c) u≤d):
    v K f c i≤degree (fringe K f c) (R.toPacking.mate p)+d:=by
  classical
  let U:=fringe K f c;let M:=R.toPacking.mate p;let O:=ownersAt K f c p
  let Y:=fun u=>U.filter fun q=>q∈near u
  have sub:fringeHeld K f c i⊆Y M ∪ O.biUnion Y:=by
    intro q qm;obtain ⟨qu,qi⟩:=Finset.mem_inter.mp qm
    have ne:q≠p:=fun eq=>(Finset.mem_sdiff.mp qu).2 (eq ▸ pt)
    have comp:q∈comparable K f c p U:=by
      refine Finset.mem_filter.mpr ⟨qu,?_⟩
      intro s sf ps
      rcases Finset.mem_insert.mp (two.subset sf) with rfl|only
      · exact qi
      · exact (absent (Finset.mem_singleton.mp only ▸ ps)).elim
    rcases comparison R ho pref pt Finset.sdiff_subset comp ne with adj|⟨u,um,adj,_⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qu,adj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u,um,Finset.mem_filter.mpr ⟨qu,adj⟩⟩)
  have pay: (∑u∈O,(Y u).card)≤∑_∈O,d:=Finset.sum_le_sum fun u um=>thin u (Finset.mem_filter.mp um).1
  rw [Finset.sum_const,smul_eq_mul] at pay
  have one:O.card*d≤d:=by simpa using Nat.mul_le_mul_right d few
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le.trans (pay.trans one)) _))

/-- Sum the strengthened fringe bill over one backup group. Its pure primary
clients already pay the full v. Single-sign clients outside that primary group
must also pay for the fringe holders outside one owner's pencil. -/
theorem surcharge {K f c i j d} {R:ProfileRoute K f c} {F:FreeRoute K f c R}
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) (agree:Aligned19.Agrees R F)
    (pure:i∈pureSigns K f c) (two:freeFor K f c={i,j})
    (few:∀p∈tagged f c,(ownersAt K f c p).card≤1)
    (thin:∀u∈fringe K f (!c),degree (fringe K f c) u≤d) :
    R.n i*v K f c i+(F.t i-R.n i)*FreeRoute.b K f c i+
    ((paired f).card-h K f c j-R.n i)*(v K f c i-d-FreeRoute.b K f c i)≤
    ∑p∈F.group i,degree (fringe K f c) (R.toPacking.mate p):=by
  classical
  let U:=F.group i;let P:=R.toPacking.group i;let S:=tagged f c \ tagHeld K f c j
  let Q:=(U\P)∩S;let N:=(U\P)\Q
  let vv:=v K f c i;let bb:=FreeRoute.b K f c i;let pay:=fun p=>degree (fringe K f c) (R.toPacking.mate p)
  have pu:P⊆U:=Aligned19.primarySubset agree pure
  have np (p) (pm:p∈S):p∉vertices K.A K.B j:=fun hit=>(Finset.mem_sdiff.mp pm).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pm).1,hit⟩)
  have su:S⊆U:=by
    intro p pm;have pt: p∈tagged f c:=(Finset.mem_sdiff.mp pm).1
    rcases Finset.mem_insert.mp (two.subset (F.labels p pt)) with eq|other
    · exact Finset.mem_filter.mpr ⟨pt,eq⟩
    · exact (np p pm (Finset.mem_singleton.mp other ▸ F.holds p pt)).elim
  have sc:S.card=(paired f).card-h K f c j:=by
    calc
      S.card=(tagged f c).card-(tagHeld K f c j).card:=Finset.card_sdiff_of_subset (show tagHeld K f c j⊆tagged f c from Finset.inter_subset_left)
      _=_:=by rw [taggedCount ho]
  have qu:Q⊆U\P:=Finset.inter_subset_left
  have qe:S\P⊆Q:=fun p pm=>Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨su (Finset.mem_sdiff.mp pm).1,(Finset.mem_sdiff.mp pm).2⟩,(Finset.mem_sdiff.mp pm).1⟩
  have qn:(paired f).card-h K f c j-R.n i≤Q.card:=by
    have delta:=Finset.card_le_card qe
    have upper:=Finset.card_le_card (Finset.inter_subset_right : S∩P⊆P)
    have diff:=Finset.card_sdiff_add_card_inter S P
    rw [sc] at diff
    change _≤P.card at upper
    change _-P.card≤_;omega
  have bp (p) (pm:p∈U):bb≤pay p:=by
    apply Finset.card_le_card;intro q qm
    have fr: q∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp qm).1).1
    have ne:q≠p:=fun eq=>(Finset.mem_sdiff.mp fr).2 (eq ▸ (Finset.mem_filter.mp pm).1)
    exact Finset.mem_filter.mpr ⟨fr,F.forces ho pref pm (Finset.mem_union_right _ qm) ne⟩
  have a:P.card*vv≤∑p∈P,pay p:=by simpa using Finset.sum_le_sum (s:=P) (fun p pm=>(R.perTag pm).2)
  have b:N.card*bb≤∑p∈N,pay p:=by
    simpa using Finset.sum_le_sum (s:=N) (fun p pm=>bp p ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp pm).1).1))
  have c':Q.card*(bb+(vv-d-bb))≤∑p∈Q,pay p:=by
    have each (p) (pm:p∈Q):bb+(vv-d-bb)≤pay p:=by
      have up: p∈U:=(Finset.mem_sdiff.mp (qu pm)).1
      have pt:= (Finset.mem_filter.mp up).1
      have one:=oneContact R ho pref pt two (np p (Finset.mem_inter.mp pm).2) (few p pt) thin
      have b0:=bp p up
      change vv≤pay p+d at one;omega
    simpa using Finset.sum_le_sum each
  have s1:=Finset.sum_sdiff pu (f:=pay);have s2:=Finset.sum_sdiff qu (f:=pay)
  have n1:=Finset.card_sdiff_of_subset pu;have n2:=Finset.card_sdiff_add_card_eq_card qu
  change N.card+Q.card=(U\P).card at n2
  have mass: N.card*bb+Q.card*bb=(U.card-P.card)*bb:=by rw [←Nat.add_mul,n2,n1]
  have lower:=Nat.mul_le_mul_right (vv-d-bb) qn
  rw [Nat.mul_add] at c'
  change P.card*vv+(U.card-P.card)*bb+(_-_-R.n i)*(vv-d-bb)≤∑p∈U,pay p
  change (∑p∈N,pay p)+(∑p∈Q,pay p)=∑p∈U\P,pay p at s2
  omega
end Cached8101.Cross.Reserve19
#print axioms Cached8101.Cross.Reserve19.surcharge

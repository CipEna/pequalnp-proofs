import PEqualNP.Research.L_meta_8101.L_meta_8101_P15BothClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenList
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P1Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K8P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K6P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K6P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K6P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Typed9X9K6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Marker9X9K6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Marker9X9K6P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Typed9X9K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Marker9X9K7P2Q2
namespace Cached8101.Cross.BlockBudget.Cert17
open SixCore (core taggedInCore)
open P15Front (Entry)
attribute [local irreducible] core near vertices pureSigns tagged fringe paired countTypes actual mixed edges
set_option maxHeartbeats 1700000
def squareRows (k:Nat):List (TypeCount×Caps):=
  if k=6 then P17Marker9X9K6P2Q2.rest else if k=7 then P17Marker9X9K7P2Q2.rest else []
def countList:List (Nat×Nat×Nat×Nat):=[(8,1,1,4),(8,1,2,3),(8,1,3,2),(8,1,4,1),(8,1,5,0),(8,2,2,2),(8,2,3,1),(8,2,4,0),(7,1,1,3),(7,1,2,2),(7,1,3,1),(7,1,4,0),(7,2,2,1),(7,2,3,0),(6,1,1,2),(6,1,2,1),(6,1,3,0),(6,2,2,0),(8,3,3,0)]
theorem legalCounts {k p q m:Nat} (lo:6≤k) (hi:k≤8) (pp:1≤p) (ord:p≤q)
    (sum:p+q+m+2=k):(k,p,q,m)∈countList:=by
  exact (by decide +kernel : ∀k:Fin 9,∀p q m:Fin 7,6≤k.val → 1≤p.val → p.val≤q.val →
    p.val+q.val+m.val+2=k.val → (k.val,p.val,q.val,m.val)∈countList)
    ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ lo pp ord sum

theorem sortedSquareRows (K:Candidate) {f S c k p q m} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (hk:(paired f).card=k) (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q)
    (hm:(mixed K f c).card=m) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (ord:p≤q):
    p=2 ∧ q=2 ∧ (k=6 ∨ k=7) ∧ (countTypes K f c,actual K f c)∈squareRows k:=by
  have lo:=allAtLeastSix K ho pref
  have hi:=Finset.card_le_card (taggedInCore ho pref c)
  rw [taggedCount ho,a] at hi
  have nine:(paired f).card≠9:=fun v=>by have h:=nineSharedFloor K ho pref tight c v a;omega
  have pp:=positivePure K ho pref c (by omega)
  have sum:=partsCount K ho c
  have opts:=legalCounts (k:=k) (p:=p) (q:=q) (m:=m) (by omega) (by omega) (by omega) ord (by omega)
  have col (v) (_:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤5:=maxDegree _ _
  have row (v) (_:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=maxDegree _ _
  have coarse {ls} (tab:Table ls k 9 9 p q m 5 5 15):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk a b hp hq hm col row e
  have typed {ls base} (tab:TypesTable ls base k 9 9 p q m 5 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk a b hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base k 9 9 p q 5 5) (inBase:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,chk⟩:=tab
    rcases chk _ inBase with yes|no;exact yes
    obtain ⟨B,bm,bad⟩:=List.any_eq_true.mp no
    have good:MarkerValid B (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card
        (pureSigns K f c).card (pureSigns K f (!c)).card 5 5:=by simpa only [hk,a,b,hp,hq] using valid B bm
    have excl:=markerSound K ho pref tight c B col row good
    rw [hk,a,b,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  simp only [countList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at opts
  rcases opts with opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P1Q1.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P1Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P1Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P1Q5.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P2Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P2Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K8P2Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K7P1Q1.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K7P1Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K7P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K7P1Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K7P2Q2.checked
    have occ:=typed P17Typed9X9K7P2Q2.checked base
    have got:=marker P17Marker9X9K7P2Q2.checked occ
    exact ⟨rfl,rfl,by decide,got⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K7P2Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K6P1Q1.checked
    have occ:=typed P17Typed9X9K6P1Q1.checked base
    have got:=marker P17Marker9X9K6P1Q1.checked occ
    exact (List.not_mem_nil got).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K6P1Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K6P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have base:=coarse Square17T99K6P2Q2.checked
    have tt:=typeTotal K f c
    rw [hm] at tt
    have eq:countTypes K f c=⟨0,0,0⟩:=by
      obtain ⟨x,y,z,h⟩:∃x y z,countTypes K f c=⟨x,y,z⟩:=by cases countTypes K f c;exact ⟨_,_,_,rfl⟩
      rw [h] at tt;change x+y+z=0 at tt;rw [h];congr 1 <;> omega
    have occ:(countTypes K f c,actual K f c)∈Square17T99K6P2Q2.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d)):=
      List.mem_map.mpr ⟨_,base,by rw [eq]⟩
    have got:=marker P17Marker9X9K6P2Q2.checked occ
    exact ⟨rfl,rfl,by decide,got⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩:=opt
    have h:=bothClosed K ho pref hk hp hq a b (by decide : 9=9 ∨ 9=10)
    omega
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.sortedSquareRows

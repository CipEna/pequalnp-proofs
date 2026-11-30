import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ThreeExtra
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
open ProfileRoute (h v)
open FreeRoute (G)
open Six18 (dep fan fanCount fanMem fanGraph graph graphMem graphCard)
attribute [local irreducible] near core vertices pureSigns actual
set_option maxHeartbeats 1500000

theorem strongCost {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (k:(paired f).card=6) (two:freeFor K f c={i,j})
    (scarce:(actual K f c).y=2) (weak:back F i=⟨3,1,0⟩) (strong:back F j=⟨3,3,0⟩)
    (Q:ProfileRoute K f (!c)) (extra:3≤∑s∈unpairedCoreSigns K f (!c),Q.n s):
    9≤(actual K f c).z ∧ 9+(depth (tagged f (!c)) (tagged f c) 1).card≤(actual K f c).z+4:=by
  classical
  let T:=tagged f c;let B:=tagged f (!c);let C:=clean K f c;let H:=G K f c j
  obtain ⟨q,one⟩:=Finset.card_eq_one.mp (show (G K f c i).card=1 from congrArg Bare16.BRow.g weak)
  have three:3≤degree B q:=extra.trans (heldClients Q (extraPencil ho pref F two one strong))
  have cc:C.card=4:=cardFour ho F k two scarce (.inl ⟨weak,strong⟩)
  have hc:H.card=3:=congrArg Bare16.BRow.g strong
  have all:C=insert q H:=by rw [show C=G K f c i∪H from cleanUnion F two,one,Finset.singleton_union]
  have out:q∉H:=by intro qm;rw [all,Finset.insert_eq_of_mem qm] at cc;omega
  have incl:fan F j⊆graph H B:=by
    intro x xm;have it:=graphMem.mp (fanGraph F ho pref j xm)
    exact graphMem.mpr ⟨(fanMem.mp xm).choose_spec.2.1,it.2⟩
  have chain:=(fanCount F j).trans ((Finset.card_le_card incl).trans (graphCard H B).le)
  change ce (back F j).t (back F j).g≤edges H B at chain;rw [strong] at chain
  change 6≤edges H B at chain
  have plus:edges C B=degree B q+edges H B:=by rw [all,symmetric (insert q H) B,symmetric H B];exact Finset.sum_insert out
  have sub:C⊆T:=Finset.sdiff_subset;have split:=splitShore sub B;have cost:=dirtyCost (B:=B) sub
  unfold actual
  change 9≤edges T B ∧ 9+(depth B T 1).card≤edges T B+4;constructor <;> omega

theorem boundary {K f c i j x y} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (fr:3≤(fringe K f c).card) (fr':3≤(fringe K f (!c)).card)
    (ij:i≠j) (two:freeFor K f c={i,j}) (xy:x≠y) (opp:pureSigns K f (!c)={x,y}) (nil':mixed K f (!c)=∅)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (Q:ProfileRoute K f (!c)) (scarce:(actual K f c).y≤2):
    (actual K f c).y=2 ∧ (fringe K f c).card≤(actual K f c).w ∧ 9≤(actual K f c).z ∧
    9+(depth (tagged f (!c)) (tagged f c) 1).card≤(actual K f c).z+4:=by
  obtain ⟨cl,eq,_,w⟩:=twoFree ho pref k fr ij two R F scarce
  have x':(actual K f (!c)).x≤2:=by rw [actualFlip];exact scarce
  have demand:=extraClients ho pref Q k fr' xy opp nil' x'
  refine ⟨eq,w,?_⟩
  rcases cl with ⟨small,big⟩|⟨small,big⟩|⟨first,second⟩
  · exact strongCost ho pref F k two eq small big Q demand
  · exact strongCost ho pref F k (two.trans (Finset.pair_comm _ _)) eq small big Q demand
  · have no:=twoCenters ho pref F two first second Q;omega

theorem narrowSeventeen {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:9≤(core K.A K.B c).card) (b:9≤(core K.A K.B (!c)).card)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2) (scarce:(actual K f c).y≤2):
    (actual K f c).y=2 ∧ (fringe K f c).card≤(actual K f c).w ∧ 9≤(actual K f c).z ∧
    17≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  classical
  let D:=actual K f c;let E:=edges (core K.A K.B c) (core K.A K.B (!c))
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  have nil':mixed K f (!c)=∅:=by rwa [mixed_swap]
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨x,y,xy,pair'⟩:=Finset.card_eq_two.mp q
  have two:freeFor K f c={i,j}:=(bareEq nil).trans pair
  have two':freeFor K f (!c)={x,y}:=(bareEq nil').trans pair'
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨Q⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref Q
  have u:3≤(fringe K f c).card:=by rw [fringeCount ho pref,k];omega
  have v:3≤(fringe K f (!c)).card:=by rw [fringeCount ho pref,k];omega
  obtain ⟨y2,w,z,cut⟩:=boundary ho pref k u v ij two xy pair' nil' R F Q scarce
  refine ⟨y2,w,z,?_⟩
  have total:D.z+D.x+D.y+D.w=E:=(shape K ho pref c (fun v _=>maxDegree _ v) (fun v _=>maxDegree _ v)).1
  change D.y=2 at y2;change 9≤D.z at z;change (fringe K f c).card≤D.w at w;change 17≤E
  by_cases xsmall:D.x≤2
  · have small:(actual K f (!c)).y≤2:=by rw [actualFlip];exact xsmall
    obtain ⟨cl,xe,_,_⟩:=twoFree ho pref k v xy two' Q G small
    have pos:5≤(depth (tagged f (!c)) (tagged f c) 1).card:=by
      simpa only [dep,Bool.not_not] using (supportProfile ho pref G xy pair' cl).1
    rw [actualFlip] at xe;change D.x=2 at xe
    change 9+(depth (tagged f (!c)) (tagged f c) 1).card≤D.z+4 at cut;omega
  · omega
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.narrowSeventeen

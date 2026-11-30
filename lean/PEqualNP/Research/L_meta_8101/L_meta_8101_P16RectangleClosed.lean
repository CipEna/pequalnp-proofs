import PEqualNP.Research.L_meta_8101.L_meta_8101_P16OccupiedDegrees
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16PhysicalRows
namespace Cached8101.Cross.BlockBudget.R16
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1300000
theorem impossible0 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨6,3,3,3⟩):False:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨L⟩:=getProfile K C.owns C.prefers (!c);obtain ⟨G⟩:=blockedFreeRoute K C.owns C.prefers L
  obtain ⟨i,j,ij,profile⟩:=profile01 C.flip L G
  let d:=depth (tagged f (!c)) (tagged f c)
  have support:5≤(d 1).card:=by
    change (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _) at profile
    rcases profile with ⟨u,v,w,x⟩|⟨u,v,w,x⟩
    · have t:=G.twoGroupSupport C.owns C.prefers ij v x
      simp only [Bool.not_not] at t
      change G.t i=2 at u;change G.t j=4 at w;rw [u,w] at t
      change 2+4≤(d 1).card+1 at t;omega
    · have t:=G.twoGroupSupport C.owns C.prefers ij.symm v x
      simp only [Bool.not_not] at t
      change G.t j=2 at u;change G.t i=4 at w;rw [u,w] at t
      change 2+4≤(d 1).card+1 at t;omega
  have layers:=threeDepths (tagged f (!c)) (tagged f c)
  rw [symmetric] at layers
  change (d 1).card+(d 2).card+(d 3).card≤(actual K f c).z at layers
  rw [C.allocation] at layers
  have mono:(d 3).card≤(d 2).card:=Finset.card_le_card (fun y m=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,Nat.le_trans (by decide : 2≤3) (Finset.mem_filter.mp m).2⟩)
  have no3 (s) (t:4≤F.t s) (g:1≤FreeRoute.g K f c s):False:=by
    have u:=F.clearedDepth C.owns C.prefers (s:=s) (d:=3) t
    change _≤(d 3).card at u;change (d 1).card+(d 2).card+(d 3).card≤6 at layers;omega
  have no2 (s) (t:3≤F.t s) (g:2≤FreeRoute.g K f c s):False:=by
    have u:=F.clearedDepth C.owns C.prefers (s:=s) (d:=2) t
    change _≤(d 2).card at u;change (d 1).card+(d 2).card+(d 3).card≤6 at layers;omega
  obtain ⟨u,v,_,opts⟩:=profile00 C R F
  rcases opts with b|b|b|b
  · exact no3 u b.1 b.2
  · exact no2 u b.1 b.2
  · exact no3 v b.1 b.2
  · exact no2 v b.1 b.2
theorem impossible3 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨6,5,4,0⟩)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):False:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨L⟩:=getProfile K C.owns C.prefers (!c);obtain ⟨G⟩:=blockedFreeRoute K C.owns C.prefers L
  obtain ⟨i,j,_,opt⟩:=profile30 C R F
  have one:∃s,5≤F.t s ∧ 1≤FreeRoute.g K f c s:=by rcases opt with u|u;exact ⟨i,u⟩;exact ⟨j,u⟩
  obtain ⟨s,t,g⟩:=one;obtain ⟨x,xg⟩:=Finset.card_pos.mp g
  have xt:=FreeRoute.taggedClearMem xg
  have xd:=F.clearIncoming C.owns C.prefers xg
  have xz:=clearNoFringe xg
  obtain ⟨i',j',_,opt'⟩:=profile31 C.flip L G
  have two:∃s,1≤G.t s ∧ 4≤FreeRoute.b K f (!c) s:=by rcases opt' with u|u;exact ⟨i',u⟩;exact ⟨j',u⟩
  obtain ⟨l,non,b⟩:=two;obtain ⟨p,pg⟩:=Finset.card_pos.mp non
  let y:=L.toPacking.mate p
  have yt:y∈tagged f c:=by simpa only [Bool.not_not] using L.toPacking.mates p (Finset.mem_filter.mp pg).1
  have yd:=G.fringeNeighbors C.owns C.prefers pg
  change _≤degree (fringe K f (!c)) y at yd
  have ne:x≠y:=by intro same;rw [←same] at yd;omega
  let A:=core K.A K.B (!c);let B:=core K.A K.B c
  have ac:A⊆sameColor (!c):=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
  have bc:B⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using (show B⊆sameColor c from fun _ m=>mem_sameColor.mpr (coreMem.mp m).1)
  have q:=fourQuota ac bc C.rightSize C.leftSize ((symmetric ..).trans e)
  have dx:=Packing.degreeMono (taggedInCore C.owns C.prefers (!c)) x
  have dy:=Packing.degreeMono (Finset.sdiff_subset : fringe K f (!c)⊆A) y
  have xi:x∈depth A B 4:=Finset.mem_filter.mpr ⟨taggedInCore C.owns C.prefers c xt,by change _≤degree A x at dx;omega⟩
  change degree (fringe K f (!c)) y≤degree A y at dy
  have yi:y∈depth A B 4:=Finset.mem_filter.mpr ⟨taggedInCore C.owns C.prefers c yt,by omega⟩
  have cap:=Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨xi,Finset.singleton_subset_iff.mpr yi⟩)
  rw [Finset.card_pair ne] at cap;omega
theorem impossible6 {K f S c} (C:State K f S c 7 9 10 2 3 0 ⟨10,0,3,2⟩):False:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨i,j,_,opt⟩:=profile60 C R F
  have one:∃s,4≤F.t s ∧ 1≤FreeRoute.g K f c s:=by rcases opt with u|u;exact ⟨i,u⟩;exact ⟨j,u⟩
  obtain ⟨s,t,g⟩:=one;obtain ⟨x,xg⟩:=Finset.card_pos.mp g
  have xt:=FreeRoute.taggedClearMem xg
  have xd:=F.clearIncoming C.owns C.prefers xg
  obtain ⟨L⟩:=getProfile K C.owns C.prefers (!c)
  obtain ⟨G⟩:=cleanExists K C.owns C.prefers L C.flip.mixedSize
  have nil:edges (tagged f (!c)) (fringe K f (!(!c)))=0:=congrArg Caps.y C.flip.allocation
  let W:=cleanPacking K C.owns C.prefers G nil
  have deg:=W.sevenCleanDegree ((taggedCount C.owns (!c)).trans C.shared)
    ((taggedCount C.owns (!(!c))).trans C.shared) C.otherPure (congrArg Caps.z C.flip.allocation).le
    (v:=x) (by simpa only [Bool.not_not] using xt)
  omega
end Cached8101.Cross.BlockBudget.R16
#print axioms Cached8101.Cross.BlockBudget.R16.impossible0
#print axioms Cached8101.Cross.BlockBudget.R16.impossible3
#print axioms Cached8101.Cross.BlockBudget.R16.impossible6

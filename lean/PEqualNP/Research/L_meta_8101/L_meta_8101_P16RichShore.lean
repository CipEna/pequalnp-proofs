import PEqualNP.Research.L_meta_8101.L_meta_8101_P16RichArithmetic
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16JointLayers
namespace Cached8101.Cross.BlockBudget.Bare16
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1100000
theorem richSupport {K f S c D} (C:State K f S c 7 11 9 3 2 0 D) (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3) (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3)
    (bound:D.y=1 ∧ D.w=2 ∧ (D.z≤8 ∨ (D.z≤9 ∧ D.x≤3))):
    7≤(depth (tagged f c) (tagged f (!c)) 1).card:=by
  classical
  obtain ⟨i,j,u,ij,iu,ju,triple⟩:=Finset.card_eq_three.mp C.pure
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp C.mixedSize
  have free:freeFor K f c=pureSigns K f c:=by
    apply Finset.Subset.antisymm _ pureSubsetFree
    intro s sf;by_contra no
    have bad:s∈mixed K f c:=Finset.mem_sdiff.mpr ⟨sf,no⟩;rw [nil] at bad;exact Finset.notMem_empty s bad
  have sum (g:OperandId 20→Nat):(∑s∈pureSigns K f c,g s)=g i+g j+g u:=by simp [triple,ij,iu,ju,Nat.add_assoc]
  let a:=pureBack F i;let b:=pureBack F j;let v:=pureBack F u
  have va:=(Three.validSmall K C.owns C.prefers R F col row (emptyMode K C.mixedSize)).1
  rw [C.shared,C.leftSize,C.allocation] at va
  have locs (s) (sm:s∈pureSigns K f c):richFact (pureBack F s):=arithmeticFact (locOf (va s sm)) bound.1
  have ha:richFact a:=locs i (by simp [triple]);have hb:richFact b:=locs j (by simp [triple]);have hv:richFact v:=locs u (by simp [triple])
  have tc:=F.count C.owns;rw [free,sum,C.shared] at tc;change a.t+b.t+v.t=7 at tc
  have costs:=F.totals C.owns C.prefers
  have ce:=costs.1;rw [free,sum] at ce;change ez a+ez b+ez v≤(actual K f c).z at ce;rw [C.allocation] at ce
  have xx':=costs.2;rw [free,sum] at xx';change xx a+xx b+xx v≤(actual K f c).x at xx';rw [C.allocation] at xx'
  obtain ⟨gc,bc⟩:=FreeRoute.pureCover K C.owns C.prefers c
  change (paired f).card≤_+(actual K f c).y at gc
  change (fringe K f c).card≤_+(actual K f c).w at bc
  have fc:(fringe K f c).card=4:=by unfold fringe;rw [Finset.card_sdiff_of_subset (SixCore.taggedInCore C.owns C.prefers c),taggedCount C.owns,C.leftSize,C.shared]
  rw [C.shared,sum,C.allocation,bound.1] at gc;rw [fc,sum,C.allocation,bound.2.1] at bc
  change 7≤a.g+b.g+v.g+1 at gc;change 4≤a.b+b.b+v.b+2 at bc
  have both:ez a+ez b+ez v≤8 ∨ (ez a+ez b+ez v≤9 ∧ xx a+xx b+xx v≤3):=by rcases bound.2.2 with h|⟨h,t⟩;exact Or.inl (ce.trans h);exact Or.inr ⟨ce.trans h,xx'.trans t⟩
  have ag:=richFirst ha hb hv tc (by omega) (by omega) both
  have bg:=richFirst hb ha hv (by omega) (by omega) (by omega) (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using both)
  have vg:=richFirst hv hb ha (by omega) (by omega) (by omega) (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using both)
  have supp:=firstLayer F C.owns C.prefers;rw [sum] at supp
  change metric 4 a+metric 4 b+metric 4 v≤_ at supp
  simp only [metric,ite_eq_left ag,ite_eq_left bg,ite_eq_left vg] at supp
  rwa [tc] at supp
theorem richCut {K f S c D} (C:State K f S c 7 9 11 2 3 0 D)
    (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3) (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3)
    (small:run 7 2 D 0 1 0 2 7 D.z D.x (7-D.y) (2-D.w) 0=true) (bounds:D.x=1 ∧ D.w=2 ∧ (D.z≤8 ∨ (D.z≤9 ∧ D.y≤3))):14≤D.z+D.y:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨L⟩:=getProfile K C.owns C.prefers (!c);obtain ⟨G⟩:=blockedFreeRoute K C.owns C.prefers L
  have l:=secondLayer F C.owns C.prefers (actualBack C R F (by decide) col row small);rw [C.shared,C.allocation] at l
  have r:=richSupport C.flip L G (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col) bounds
  simp only [Bool.not_not] at r
  have cap:=threeDepths (tagged f (!c)) (tagged f c);rw [symmetric (tagged f (!c)) (tagged f c)] at cap
  change _≤(actual K f c).z at cap;rw [C.allocation] at cap;omega
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.richCut

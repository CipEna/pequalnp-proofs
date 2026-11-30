import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ColumnModel
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core coreMem)
open Restricted (omissions omissionPencil)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns omissions actual
set_option maxHeartbeats 2000000

theorem fees {K f c d U} (P:Routes K f c) (Q:Routes K f d) (op:(!d)=c) (J:Frame U)
    (side:U=fringe K f (!c)) (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9):
    prices (panel Q J) (weights (extrasFor P J)) (actual K f c) P.left P.right:=by
  classical
  let X:=fringe K f c;let H:=h K f c;let Vv:=v K f c;let T:=tagMarkers K f c
  let O:=fun s=>(X∩omissions K c s).card
  have ux:X.card=3:=by change (fringe K f c).card=3;rw [Fringe18.fringeCount ho pref,a,k]
  let key:=fun n=>f (J.p n)
  obtain ⟨xy,xz,yz,three⟩:=frameOwned J side ho
  have all (fn:OperandId 20→Nat):(∑s∈labelsAll K f c,fn s)=fn P.i+fn P.j+(fn (key 0)+fn (key 1)+fn (key 2)):=by
    rw [sumParts K f c,P.pair,P.nil,Finset.sum_pair P.ij,Finset.sum_empty,Nat.add_zero,three]
    simp [Finset.sum_insert,xy,xz,yz,key,Nat.add_assoc]
  have tag (s):T s≤6-H s:=by have bound:=disjointMarkers (s:=s) (c:=c) ho;rw [k] at bound;change H s+T s≤6 at bound;omega
  have fr (s):O s≤3-Vv s:=by
    have dis:Disjoint (fringeHeld K f c s) (X∩omissions K c s):=Finset.disjoint_left.mpr
      (fun p ph pm=>Restricted.omissionAbsent (Finset.mem_inter.mp pm).2 (Finset.mem_inter.mp ph).2)
    have sub:fringeHeld K f c s∪(X∩omissions K c s)⊆X:=Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have n:=Finset.card_le_card sub;rw [Finset.card_union_of_disjoint dis,ux] at n
    change Vv s+O s≤3 at n;omega
  have col (i):color (J.p i)=(!c):=(coreMem.mp (Finset.mem_sdiff.mp (side.subset (J.mem i))).1).1
  have mark (i):T (key i)≤min (siteOf Q (J.p i)).x (6-H (key i)):=by
    apply le_min _ (tag _);change T _≤degree (tagged f (!d)) _;rw [op]
    apply Finset.card_le_card;intro p pm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp pm).1,omissionPencil (col i) (ho _).1 (Finset.mem_inter.mp pm).2⟩
  have waste (i):O (key i)≤(siteOf Q (J.p i)).w:=by
    change O _≤degree (fringe K f (!d)) _;rw [op]
    apply Finset.card_le_card;intro p pm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp pm).1,omissionPencil (col i) (ho _).1 (Finset.mem_inter.mp pm).2⟩
  have pairA:=P.R.splitDemand ho pref
  dsimp only at pairA;obtain ⟨ta,fa⟩:=pairA;rw [k,all] at ta fa
  change 6*X.card≤(actual K f c).x+_ at fa;rw [ux] at fa
  have tpaid (s):H s*T s≤H s*(6-H s):=Nat.mul_le_mul_left _ (tag s)
  have fpaid (s):H s*O s≤H s*(3-Vv s):=Nat.mul_le_mul_left _ (fr s)
  let tt:=fun i=>tagFee (siteOf Q (J.p i)) (H (key i))
  let ff:=fun i=>fringeFee (siteOf Q (J.p i)) (H (key i))
  have mt (i):H (key i)*T (key i)≤tt i:=Nat.mul_le_mul_left _ (mark i)
  have mf (i):H (key i)*O (key i)≤ff i:=Nat.mul_le_mul_left _ (waste i)
  change 30≤(actual K f c).z+(H P.i*T P.i+H P.j*T P.j+(H (key 0)*T (key 0)+H (key 1)*T (key 1)+H (key 2)*T (key 2))) at ta
  change 18≤(actual K f c).x+(H P.i*O P.i+H P.j*O P.j+(H (key 0)*O (key 0)+H (key 1)*O (key 1)+H (key 2)*O (key 2))) at fa
  change 30≤(actual K f c).z+H P.i*(6-H P.i)+H P.j*(6-H P.j)+(tt 0+tt 1+tt 2) ∧
    18≤(actual K f c).x+H P.i*(3-Vv P.i)+H P.j*(3-Vv P.j)+(ff 0+ff 1+ff 2)
  have a1:=tpaid P.i;have a2:=tpaid P.j;have b1:=fpaid P.i;have b2:=fpaid P.j
  have t:=Nat.add_le_add (Nat.add_le_add (mt 0) (mt 1)) (mt 2);have f':=Nat.add_le_add (Nat.add_le_add (mf 0) (mf 1)) (mf 2)
  constructor <;> omega
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.fees

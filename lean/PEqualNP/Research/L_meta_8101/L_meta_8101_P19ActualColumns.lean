import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ColumnModel
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core coreMem taggedInCore)
open FreeRoute (G B)
open ProfileRoute (v h)
open Reserve19 (coversAt patch)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1500000

theorem measured {K f c U} (P:Routes K f c) (J:Frame U) (side:U=fringe K f c)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f):
    registered (panel P J) (actual K f c) P.left P.right:=by
  classical
  have fr (q):J.p q∈fringe K f c:=side.subset (J.mem q)
  have stat (g:Site→Nat):(panel P J).sum g=∑p∈fringe K f c,g (siteOf P p):=by rw [←side,J.sum];exact sumRead .. 
  have counted (S:Finset V) (sub:S⊆fringe K f c):
      (∑p∈fringe K f c,bitN (decide (p∈S)))=S.card:=by
    simp only [bitN,decide_eq_true_eq,Finset.sum_boole]
    apply congrArg Finset.card;ext p;simp only [Finset.mem_filter];exact ⟨And.right,fun m=>⟨sub m,m⟩⟩
  have vcount (s): (panel P J).sum (fun q=>bitN (has q s))=v K f c (signAt P s):=by
    rw [stat];simp only [hasEq];unfold ProfileRoute.v fringeHeld
    simp only [bitN,decide_eq_true_eq,Finset.sum_boole];try rfl
  have bcount (s): (panel P J).sum (fun q=>bitN (clearBit q s))=FreeRoute.b K f c (signAt P s):=by
    rw [stat];trans (∑p∈fringe K f c,bitN (decide (p∈B K f c (signAt P s))))
    · exact Finset.sum_congr rfl fun p pu=>congrArg bitN (clearEq P pu s)
    · exact counted _ (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have total_x:(panel P J).sum Site.x=(actual K f c).x:=by rw [stat];exact symmetric (tagged f (!c)) (fringe K f c)
  have total_w:(panel P J).sum Site.w=(actual K f c).w:=by rw [stat];unfold actual;exact symmetric _ _
  refine ⟨total_x,total_w,vcount false,vcount true,bcount false,bcount true,?_⟩
  intro k;let p:=J.p k;have pu:p∈fringe K f c:=fr k
  change demands ((tripleOf _).at' k) P.left P.right;rw [tripleRead]
  have two:freeFor K f c={P.i,P.j}:=(Fringe18.bareEq P.nil).trans P.pair
  obtain ⟨s,fs,hit,use⟩:=(Reserve19.paidFringe P.F ho pref pu).2
  have available:(usable (siteOf P p) false P.left || usable (siteOf P p) true P.right)=true:=by
    rw [Bool.or_eq_true]
    rcases Finset.mem_insert.mp (two.subset fs) with eq|only
    · apply Or.inl;apply (usableEq P pu false).mpr;simpa [eq,signAt] using And.intro hit use
    · apply Or.inr;apply (usableEq P pu true).mpr;simpa [Finset.mem_singleton.mp only,signAt] using And.intro hit use
  have cover:((siteOf P p).l || (siteOf P p).r)=true:=by
    rw [Bool.or_eq_true]
    rcases Finset.mem_insert.mp (two.subset fs) with eq|only
    · exact Or.inl (decide_eq_true (eq ▸ hit))
    · exact Or.inr (decide_eq_true (Finset.mem_singleton.mp only ▸ hit))
  have maxD:(siteOf P p).x+(siteOf P p).w≤5:=by
    let a:=tagged f (!c);let b:=fringe K f (!c)
    let adj:=fun q:V=>q∈near p
    have dis:Disjoint (a.filter adj) (b.filter adj):=Finset.disjoint_left.mpr fun q h m=>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp m).1).2 (Finset.mem_filter.mp h).1
    have sub:a.filter adj∪b.filter adj⊆near p:=Finset.union_subset (fun _ m=>(Finset.mem_filter.mp m).2) (fun _ m=>(Finset.mem_filter.mp m).2)
    change (a.filter adj).card+(b.filter adj).card≤5
    simpa only [Finset.card_union_of_disjoint dis,nearFive] using Finset.card_le_card sub
  change demands (siteOf P p) P.left P.right
  have pay:=Reserve19.fringePerPoint P.F ho pref P.ij pu
  refine ⟨cover,maxD,?_,?_,available⟩
  · simpa only [ticks,siteOf,decide_eq_true_eq,Routes.left,Routes.right,pureItem] using pay.1
  · unfold ticks;rw [clearEq P pu,clearEq P pu];simpa [signAt,Routes.left,Routes.right,pureItem,siteOf] using pay.2

theorem siteBound {K f c U} (P:Routes K f c) (J:Frame U) (side:U=fringe K f c)
    (ho:∀p,Owns K.A K.B p (f p)) (k6:(paired f).card=6) (k:Fin 3) (s:Bool):
    (coversAt P.F (J.p k) (signAt P s)).card≤priceAt (panel P J) k s (pureItem P.R P.F (signAt P s)):=by
  classical
  let p:=J.p k;let a:=signAt P s;let W:=panel P J;let X:=patch K f c a p
  let C:=coversAt P.F p a;let r:=pureItem P.R P.F a
  have ck (j):W.at' j=siteOf P (J.p j):=tripleRead .. 
  have fr (j):J.p j∈fringe K f c:=side.subset (J.mem j)
  have cm:=Reserve19.columnBounds P.F ho p a
  have neg:(¬(p∈vertices K.A K.B a ∧ (P.F.t a<2 ∨ X.card≤2))) → C.card=0:=by
    intro h;apply cm.2.2.2.2;by_cases b:p∈vertices K.A K.B a
    · have a0:¬P.F.t a<2:=fun t=>h ⟨b,Or.inl t⟩;have a1:¬X.card≤2:=fun x=>h ⟨b,Or.inr x⟩;exact Or.inr ⟨Nat.le_of_not_gt a0,Nat.lt_of_not_ge a1⟩
    · exact Or.inl b
  have six:C.card≤6:=cm.1.trans_eq k6
  have sz:minusMass (W.at' k) s r=X.card:=by rw [ck];exact massEq P (fr k) s
  change C.card≤priceAt W k s r
  simp only [priceAt];split
  · have rate (j):C.card≤(if j≠k ∧ clearBit (W.at' j) s then (W.at' j).x else 6):=by
      split
      · rename_i yes
        have bit:=yes.2;rw [ck,clearEq P (fr j),decide_eq_true_eq] at bit
        have inX:J.p j∈X:=Finset.mem_erase.mpr ⟨fun h=>yes.1 (J.inj h),Finset.mem_union_right _ bit⟩
        rw [ck];exact cm.2.2.2.1 _ inX
      · exact six
    apply le_min _ (le_min (rate 0) (le_min (rate 1) (rate 2)))
    rw [sz];split
    · exact cm.2.1 ‹_›
    split
    · exact cm.2.2.1 ‹_›
    · exact six
  · rename_i no;apply Nat.le_of_eq;apply neg;intro use
    apply no;rw [ck];exact (usableEq P (fr k) s).mpr use

theorem aggregateBound {K f c U} (P:Routes K f c) (J:Frame U) (side:U=fringe K f c)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (k6:(paired f).card=6) (k:Fin 3):
    h K f (!c) (f (J.p k))≤priceAt (panel P J) k false P.left+priceAt (panel P J) k true P.right:=by
  have sub:=(Reserve19.paidFringe P.F ho pref (side.subset (J.mem k))).1
  rw [Fringe18.bareEq P.nil,P.pair,Finset.biUnion_insert] at sub;simp only [Finset.singleton_biUnion] at sub
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (siteBound P J side ho k6 k false) (siteBound P J side ho k6 k true)))
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.aggregateBound

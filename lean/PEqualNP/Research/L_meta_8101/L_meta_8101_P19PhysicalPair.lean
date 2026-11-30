import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ActualColumns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19PhysicalPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Inspector
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns actual
set_option maxHeartbeats 1200000

theorem priced {K f c d U} (P:Routes K f c) (Q:Routes K f d) (J:Frame U) (side:U=fringe K f c)
    (op:(!c)=d) (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B d).card=9) (E:Extras):
    agreesWith (actual K f d) ⟨P.left,P.right,E⟩ ⟨Q.left,Q.right,extrasFor Q J⟩ (panel P J)=true:=by
  have back:(!d)=c:=by rw [←op,Bool.not_not]
  apply decide_eq_true;constructor
  · intro j
    have h:=aggregateBound P J side ho pref k j;rw [op] at h
    have ht:(weights (extrasFor Q J)).at' j=ProfileRoute.h K f d (f (J.p j)):=by fin_cases j <;> rfl
    change (weights (extrasFor Q J)).at' j≤_;rw [ht];exact h
  · exact fees Q P op J (by simpa only [back] using side) ho pref k a

theorem thinIff {K f c U} (P:Routes K f c) (J:Frame U):
    thin (panel P J) ↔ ∀p∈U,degree (fringe K f (!c)) p≤1:=by
  constructor
  · rintro ⟨a,b,c'⟩ p pm
    have member:p∈{J.p 0,J.p 1,J.p 2}:=J.elements.subset pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl;exact a;exact b;exact c'
  · intro h;exact ⟨h _ (J.mem 0),h _ (J.mem 1),h _ (J.mem 2)⟩

theorem physicalPair {K f c D bank km Z Omax} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2) (eq:actual K f c=D)
    (bk:BankOK bank 9 km 5 3 Z Omax) (km6:6≤km) (z:D.z≤Z) (om:D.y+D.w≤Omax) (om':D.x+D.w≤Omax)
    (w:D.w≤2):
    ∃l r:Key,ordered l.r l.s l.E ∧ ordered r.r r.s r.E ∧
      light D.z (sigOf D l) ∧ light D.z (sigOf D.flip r) ∧
      (Five17.Valid 6 3 D l.r ∧ Five17.Valid 6 3 D l.s ∧ Fits bank 9 6 3 0 D l.r l.s zero ∧ Five17.TagFit bank 6 3 0 D l.r l.s zero ∧
       alignFit D l.r l.s ∧ legal l.E.u ∧ legal l.E.v ∧ legal l.E.w ∧ ownerFit D l.r l.s l.E) ∧
      (Five17.Valid 6 3 D.flip r.r ∧ Five17.Valid 6 3 D.flip r.s ∧ Fits bank 9 6 3 0 D.flip r.r r.s zero ∧ Five17.TagFit bank 6 3 0 D.flip r.r r.s zero ∧
       alignFit D.flip r.r r.s ∧ legal r.E.u ∧ legal r.E.v ∧ legal r.E.w ∧ ownerFit D.flip r.r r.s r.E) ∧
      possible D l r (panels D l.r l.s) (panels D.flip r.r r.s)=true:=by
  have aa:(core K.A K.B (!(!c))).card=9:=by rwa [Bool.not_not]
  have pp:(pureSigns K f (!(!c))).card=2:=by rwa [Bool.not_not]
  obtain ⟨P0⟩:=routesExist ho pref k a p q;obtain ⟨P,ps⟩:=sortRoutes P0
  obtain ⟨Q0⟩:=routesExist ho pref k b q pp;obtain ⟨Q,qs⟩:=sortRoutes Q0
  let U:=fringe K f c;let Vv:=fringe K f (!c)
  have uc:U.card=3:=by rw [show U=fringe K f c from rfl,Fringe18.fringeCount ho pref,a,k]
  have vc:Vv.card=3:=by rw [show Vv=fringe K f (!c) from rfl,Fringe18.fringeCount ho pref,b,k]
  obtain ⟨I0⟩:=frameExists uc;obtain ⟨I,il,ir⟩:=sortedFrame I0 (fun u=>ownCode (entry Q.R (f u)))
  obtain ⟨J0⟩:=frameExists vc;obtain ⟨J,jl,jr⟩:=sortedFrame J0 (fun u=>ownCode (entry P.R (f u)))
  let l:Key:=⟨P.left,P.right,extrasFor P J⟩;let r:Key:=⟨Q.left,Q.right,extrasFor Q I⟩
  have flip:actual K f (!c)=D.flip:=by rw [actualFlip,eq]
  have us:U=fringe K f (!(!c)):=by rw [Bool.not_not]
  have L:=tracked P J rfl ho pref k a b eq bk km6 z om
  have H:=tracked Q I us ho pref k b aa flip bk km6 z om'
  have cmp:=linkedCompatible L H eq flip;obtain ⟨ll,rr⟩:=bothLight cmp
  refine ⟨l,r,⟨ps,jl,jr⟩,⟨qs,il,ir⟩,ll,rr,⟨L.left,L.right,L.fit,L.tag,L.aligned,L.u,L.v,L.w,L.owners⟩,
    ⟨H.left,H.right,H.fit,H.tag,H.aligned,H.u,H.v,H.w,H.owners⟩,?_⟩
  have lreg:=measured P I rfl ho pref;rw [eq] at lreg
  have rreg:=measured Q J rfl ho pref;rw [flip] at rreg
  have lp:=priced P Q I rfl rfl ho pref k b l.E;rw [flip] at lp
  have rp:=priced Q P J rfl (Bool.not_not _) ho pref k a r.E;rw [eq] at rp
  apply pairedPossible (inPanels lreg) (inPanels rreg) lp rp cmp
  · intro h;apply actualPenalty Q I us ho pref k flip ((thinIff P I).mp h)
  · intro h;apply actualPenalty P J rfl ho pref k eq
    simpa only [Bool.not_not] using (thinIff Q J).mp h
  · have cap:edges U Vv≤2:=by have h:=w;rw [←eq] at h;unfold actual at h;exact h
    rcases thinSide cap with thinR|thinL
    · right;apply (thinIff Q J).mpr;simpa only [Bool.not_not] using thinR
    · left;exact (thinIff P I).mpr thinL
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.physicalPair

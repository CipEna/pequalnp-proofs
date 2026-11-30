import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TrianglePacking
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ActualScores
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TriangleCost
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 900000
theorem richUnique {c} {A B:Finset V} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) {p q} (pm:p∈A) (qm:q∈A)
    (dp:2<degree B p) (dq:2<degree B q) : p=q:=by
  classical
  by_contra ne
  have sub:({p,q}:Finset V)⊆A:=by intro x xm;simp only [Finset.mem_insert,Finset.mem_singleton] at xm;rcases xm with rfl|rfl <;> assumption
  have opp:A⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using ap
  have test:=Density.windowsChecked (10,10,15,1) (by decide)
  have tail:=Density.tailBound bp opp (t:=1) (by rwa [bb,aa,symmetric B A,e])
  have le:=Finset.sum_le_sum_of_subset (f:=fun v=>degree B v-2) sub
  rw [Finset.sum_pair ne] at le
  change (∑v∈A,(degree B v-2))≤1 at tail
  omega
theorem commonTriangleAnchor {c} {A B P L Q N:Finset V} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) (F:TriangleFrame c P L) (G:TriangleFrame c Q N)
    (pa:P⊆A) (lb:L⊆B) (qa:Q⊆A) (nb:N⊆B) : ∃p∈P∩Q,2<degree B p:=by
  have spot {X Y} (T:TriangleFrame c X Y) (xa:X⊆A) (yb:Y⊆B) : ∃p∈X,2<degree B p:=by
    by_contra! no; have h:=T.isolationCost ap bp xa yb no bb.ge; omega
  obtain ⟨p,pm,dp⟩:=spot F pa lb
  obtain ⟨q,qm,dq⟩:=spot G qa nb
  obtain rfl:=richUnique ap bp aa bb e (pa pm) (qa qm) dp dq
  exact ⟨p,Finset.mem_inter.mpr ⟨pm,qm⟩,dp⟩
def Assigned.clearPacking {T M J} (D:Assigned T M J) : Packing D.C M J where
  label:=D.lab
  mate:=D.mate
  labels:=fun p pm=>D.inside p (D.clean pm)
  mates:=by
    have sub:T.image D.mate⊆M:=D.onto.le
    exact fun p pm=>sub (Finset.mem_image.mpr ⟨p,D.clean pm,rfl⟩)
  unique:=fun _ pm _ qm=>D.inj (D.clean pm) (D.clean qm)
  cross:=fun p pm q qm eq ne=>D.force q qm p (D.clean pm) eq.symm ne

theorem Assigned.clearSupply {T M J c} (D:Assigned T M J) {A B:Finset V} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (ta:T⊆A) (mb:M⊆B) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) : D.C.card≤2*J.card+1:=by
  have one:=D.clearPacking.atMostOneTriple ap bp (D.clean.trans ta) mb aa bb e
  exact D.clearPacking.triangleCounts.1.trans (Nat.add_le_add_left one _)
theorem squareFreeCapacity (K:Candidate) {f} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) :
    (paired f).card≤2*(freeFor K f c).card+1+(BlockBudget.actual K f c).y:=by
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let D:=freeAssigned F ho pref
  have cap:=D.clearSupply (fun _ h=>mem_sameColor.mpr (coreMem.mp h).1) (fun _ h=>mem_sameColor.mpr (coreMem.mp h).1)
    (taggedInCore ho pref c) (taggedInCore ho pref (!c)) a b e
  have gap:=missedCost (tagged f c) (fringe K f (!c))
  change (tagged f c).card≤D.C.card+(BlockBudget.actual K f c).y at gap
  rw [taggedCount ho c] at gap
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.commonTriangleAnchor
#print axioms Cached8101.Cross.squareFreeCapacity
namespace Cached8101.Cross.TriangleFrame
attribute [local irreducible] near
set_option maxHeartbeats 950000
def outP (L:Finset V) (c:Bool):=exterior L (!c)
theorem trimRegular {E H U Z:Finset V} (uh:U⊆E) (zh:Z⊆H) (e:E.card=9) (u:U.card=6) (z:Z.card=6)
    (a:∀p∈E,degree H p=2) (b:∀l∈H,degree E l=2) : edges U Z=6+edges (E\U) (H\Z):=by
  have et:edges U H=12:=by rw [symmetric];unfold edges;rw [Finset.sum_congr rfl (fun i im=>a i (uh im)),Finset.sum_const,smul_eq_mul,u]
  have ed:edges E Z=12:=by unfold edges;rw [Finset.sum_congr rfl (fun i im=>b i (zh im)),Finset.sum_const,smul_eq_mul,z]
  have ht:edges E H=18:=by rw [symmetric];unfold edges;rw [Finset.sum_congr rfl a,Finset.sum_const,smul_eq_mul,e]
  have l:=splitShore uh H;have m:=splitShore uh Z
  have n:=Finset.sum_sdiff (f:=degree (E\U)) zh;change edges (E\U) (H\Z)+edges (E\U) Z=edges (E\U) H at n
  omega

theorem trimMatching {E H U Z X Y:Finset V} (xe:X⊆E) (yh:Y⊆H)
    (row:∀p∈X,degree Y p≤1) (col:∀l∈Y,degree X l≤1) :
    edges X Y≤edges (E\U) (H\Z)+(X∩U).card+(Y∩Z).card:=by
  classical
  let I:=X∩U;let J:=Y∩Z
  have ix:I⊆X:=Finset.inter_subset_left;have jy:J⊆Y:=Finset.inter_subset_left
  have ru:edges I Y≤I.card:=by
    rw [symmetric];have s:=Finset.sum_le_sum (s:=I) (fun p pm=>row p (ix pm));simpa [edges] using s
  have cu:edges (X\I) J≤J.card:=by
    have s:=Finset.sum_le_sum (s:=J) (fun l lm=>(Packing.degreeMono (Finset.sdiff_subset : X\I⊆X) l).trans (col l (jy lm)))
    simpa [edges] using s
  have a:X\I⊆E\U:=by
    intro v vm;obtain ⟨vx,no⟩:=Finset.mem_sdiff.mp vm;exact Finset.mem_sdiff.mpr ⟨xe vx,fun vu=>no (Finset.mem_inter.mpr ⟨vx,vu⟩)⟩
  have b:Y\J⊆H\Z:=by
    intro l lm;obtain ⟨ly,no⟩:=Finset.mem_sdiff.mp lm;exact Finset.mem_sdiff.mpr ⟨yh ly,fun lz=>no (Finset.mem_inter.mpr ⟨ly,lz⟩)⟩
  have le:=edgesMono a b
  have eq:=splitShore ix Y;have part:=Finset.sum_sdiff (f:=degree (X\I)) jy
  change edges (X\I) (Y\J)+edges (X\I) J=edges (X\I) Y at part
  change edges X Y≤edges (E\U) (H\Z)+I.card+J.card
  omega

theorem twoExteriorJoins {c P L} (F:TriangleFrame c P L) {q y:V}
    (qc:color q=c) (yc:color y=(!c)) (qo:q∉P) (yo:y∉L) (lq:degree L q=1) (py:degree P y=1)
    (apart:q∉near y) :
    2≤edges (near y∩outP L c) (near q∩exterior P c):=by
  classical
  let E:=outP L c; let H:=exterior P c;let X:=near y∩E;let Y:=near q∩H
  have nx:X.card=3:=by
    change (near y∩exterior L (!c)).card=3;rw [intersections,F.flip.exteriorDegree yc yo,py]
  have ny:Y.card=3:=by change (near q∩exterior P c).card=3;rw [intersections,F.exteriorDegree qc qo,lq]
  have one (l) (lm:l∈Y):degree (near y) l=1:=by
    obtain ⟨lq',lh⟩:=Finset.mem_inter.mp lm
    have ne:l≠y:=by rintro rfl;exact apart (near_mem.mpr (near_mem.mp lq').symm)
    have lc:=mem_sameColor.mp (Finset.mem_filter.mp lh).1
    have pos:=Finset.card_pos.mpr (planeMeet l y ne (lc.trans yc.symm))
    have mx:=commonSmall l y ne;rw [intersections] at pos mx;omega
  have total:edges (near y) Y=3:=by unfold edges;rw [Finset.sum_congr rfl one,Finset.sum_const,smul_eq_mul,ny]
  have pos:0<(near y∩P).card:=by rw [intersections,py];decide
  obtain ⟨p,pm⟩:=Finset.card_pos.mp pos
  obtain ⟨pn,pp⟩:=Finset.mem_inter.mp pm
  have non:p∉E:=by
    intro pe;have zero:degree L p=0:=(Finset.mem_filter.mp pe).2;have two:=F.twoP p pp;omega
  let Z:=near y\X
  have pz:p∈Z:=Finset.mem_sdiff.mpr ⟨pn,fun x=>non (Finset.mem_inter.mp x).2⟩
  have pc:degree Y p=0:=by
    apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l lm;obtain ⟨ly,lp⟩:=Finset.mem_filter.mp lm
    have z:degree P l=0:=(Finset.mem_filter.mp (Finset.mem_inter.mp ly).2).2
    have on:p∈P.filter (fun a=>a∈near l):=Finset.mem_filter.mpr ⟨pp,near_mem.mpr (near_mem.mp lp).symm⟩
    have nz:=Finset.card_pos.mpr ⟨p,on⟩;change 0<degree P l at nz;omega
  have each (v) (vm:v∈Z.erase p):degree Y v≤1:=by
    have vert:=(Finset.mem_sdiff.mp (Finset.mem_erase.mp vm).2).1
    have ne:v≠q:=fun h=>apart (h ▸ vert)
    have up:=Packing.degreeMono (Finset.inter_subset_left : Y⊆near q) v
    have sm:=commonSmall v q ne;rw [intersections] at sm;exact up.trans sm
  have eq:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : X⊆near y)
  change Z.card+X.card=(near y).card at eq;rw [nearFive] at eq
  have er:=Finset.card_erase_add_one pz
  have cap:=Finset.sum_le_sum each;rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at cap
  have sum:=Finset.sum_erase_add _ (degree Y) pz
  change _+degree Y p=edges Y Z at sum
  have sp:=splitShore (Finset.inter_subset_left : X⊆near y) Y
  change edges Z Y+edges X Y=edges (near y) Y at sp;rw [symmetric Z Y] at sp
  change 2≤edges X Y
  omega
end Cached8101.Cross.TriangleFrame
#print axioms Cached8101.Cross.TriangleFrame.twoExteriorJoins
namespace Cached8101.Cross.TriangleFrame
attribute [local irreducible] near
set_option maxHeartbeats 1000000
theorem exteriorContact {c P L} (F:TriangleFrame c P L) {q y:V} {U Z:Finset V}
    (qc:color q=c) (yc:color y=(!c)) (qo:q∉P) (yo:y∉L) (lq:degree L q=1) (py:degree P y=1)
    (ue:U⊆outP L c) (zh:Z⊆exterior P c) (u:U.card=6) (z:Z.card=6)
    (budget:edges (insert q U) (insert y Z)≤7) : q∈near y:=by
  classical
  by_contra no
  let E:=outP L c;let H:=exterior P c;let X:=near y∩E;let Y:=near q∩H
  have disP {p} (pm:p∈E):p∉P:=by
    intro pp;have d:degree L p=0:=(Finset.mem_filter.mp pm).2;have two:=F.twoP _ pp;omega
  have disL {l} (lm:l∈H):l∉L:=by
    intro ll;have d:degree P l=0:=(Finset.mem_filter.mp lm).2;have two:=F.twoL _ ll;omega
  have ep (p) (pm:p∈E):degree H p=2:=by
    have col:=mem_sameColor.mp (Finset.mem_filter.mp pm).1
    have d:=F.exteriorDegree (by simpa only [Bool.not_not] using col : color p=c) (disP pm)
    change degree H p=2+degree L p at d;rw [(Finset.mem_filter.mp pm).2] at d;exact d
  have hl (l) (lm:l∈H):degree E l=2:=by
    have d:=F.flip.exteriorDegree (mem_sameColor.mp (Finset.mem_filter.mp lm).1) (disL lm)
    change degree E l=2+degree P l at d;rw [(Finset.mem_filter.mp lm).2] at d;exact d
  have base:=trimRegular ue zh F.flip.exteriorSize u z ep hl
  have ex:=F.twoExteriorJoins qc yc qo yo lq py no
  have row (p) (pm:p∈X):degree Y p≤1:=by
    have ne:p≠q:=fun h=>no (h ▸ (Finset.mem_inter.mp pm).1)
    have le:=Packing.degreeMono (Finset.inter_subset_left : Y⊆near q) p
    have co:=commonSmall p q ne;rw [intersections] at co;exact le.trans co
  have col (l) (lm:l∈Y):degree X l≤1:=by
    have ne:l≠y:=by rintro rfl;exact no (near_mem.mpr (near_mem.mp (Finset.mem_inter.mp lm).1).symm)
    have le:=Packing.degreeMono (Finset.inter_subset_left : X⊆near y) l
    have co:=commonSmall l y ne;rw [intersections] at co;exact le.trans co
  have cut:=trimMatching (Finset.inter_subset_right : X⊆E) (Finset.inter_subset_right : Y⊆H) (U:=U) (Z:=Z) row col
  have left:X∩U=near y∩U:=by ext v;simp only [X,Finset.mem_inter];exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,ue h.2⟩,h.2⟩⟩
  have right:Y∩Z=near q∩Z:=by ext v;simp only [Y,Finset.mem_inter];exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,zh h.2⟩,h.2⟩⟩
  rw [left,right,intersections,intersections] at cut
  have qout:q∉U:=fun h=>by have nil:degree L q=0:=(Finset.mem_filter.mp (ue h)).2;omega
  have yout:y∉Z:=fun h=>by have nil:degree P y=0:=(Finset.mem_filter.mp (zh h)).2;omega
  have add {A:Finset V} {p v:V} (out:p∉A):degree (insert p A) v=(if p∈near v then 1 else 0)+degree A v:=by
    unfold degree;by_cases hit:p∈near v
    · simp [Finset.filter_insert,hit,Finset.card_insert_of_notMem,out,show p∉A.filter (fun x=>x∈near v) from fun h=>out (Finset.mem_filter.mp h).1,Nat.add_comm]
    · simp [Finset.filter_insert,hit]
  have sum:edges (insert q U) Z=degree Z q+edges U Z:=by
    rw [symmetric,edges,Finset.sum_insert qout];change _=degree Z q+edges U Z;rw [symmetric U Z];rfl
  have total:edges (insert q U) (insert y Z)=degree (insert q U) y+edges (insert q U) Z:=Finset.sum_insert yout
  rw [total,add qout,if_neg no,sum] at budget
  change edges U Z=6+edges (E\U) (H\Z) at base
  change 2≤edges X Y at ex
  change edges X Y≤edges (E\U) (H\Z)+degree U y+degree Z q at cut
  omega
end Cached8101.Cross.TriangleFrame
#print axioms Cached8101.Cross.TriangleFrame.exteriorContact
namespace Cached8101.Cross.TriangleFrame
attribute [local irreducible] near
set_option maxHeartbeats 1400000
theorem squareSlice {c P L A B} (F:TriangleFrame c P L) (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (pa:P⊆A) (lb:L⊆B)
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) :
    edges P B=7 ∧ ∃y∈B\L,degree P y=1 ∧ B\L=insert y (B∩exterior P c) ∧ (B∩exterior P c).card=6:=by
  classical
  let H:=exterior P c;let Z:=B\L
  obtain ⟨p,pm,rich⟩:∃p∈P,2<degree B p:=by by_contra! iso;have h:=F.isolationCost ap bp pa lb iso bb.ge;omega
  have deg (q) (qm:q∈P):2≤degree B q:=(F.twoP q qm).symm.le.trans (Packing.degreeMono lb q)
  have plus:=Finset.sum_le_sum (s:=P.erase p) (fun q qm=>deg q (Finset.mem_erase.mp qm).2)
  have count:=Finset.card_erase_add_one pm
  have add:=Finset.sum_erase_add P (degree B) pm
  have size:=F.sizeP
  rw [Finset.sum_const,smul_eq_mul] at plus
  change _+degree B p=edges B P at add
  have lo:7≤edges P B:=by rw [symmetric];omega
  have opp:A⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using ap
  have bound:=Density.tailBound bp opp (t:=1) (by rw [aa,bb,symmetric B A,e];exact Density.windowsChecked (10,10,15,1) (by decide))
  have cap:=Finset.sum_le_sum (s:=P) (fun q _=>show degree B q≤2+(degree B q-2) by omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cap
  change edges B P≤_ at cap
  have tail:=Finset.sum_le_sum_of_subset (f:=fun q=>degree B q-2) pa
  change (∑q∈A,(degree B q-2))≤1 at bound
  have seven:edges P B=7:=by rw [symmetric] at lo ⊢;omega
  have cl:=F.classEquation bp;rw [Finset.inter_eq_right.mpr lb,bb,F.sizeL,seven] at cl
  have zh:(B∩H).card=6:=by change 7+(B∩H).card=_ at cl;omega
  have zhSub:B∩H⊆Z:=by
    intro y ym;obtain ⟨yb,yh⟩:=Finset.mem_inter.mp ym
    have nil:degree P y=0:=(Finset.mem_filter.mp yh).2
    exact Finset.mem_sdiff.mpr ⟨yb,fun yl=>by have two:=F.twoL _ yl;omega⟩
  have cz:=Finset.card_sdiff_add_card_eq_card lb
  change Z.card+L.card=B.card at cz
  have gap:=Finset.card_sdiff_add_card_eq_card zhSub
  have sl:=F.sizeL
  obtain ⟨y,solo⟩:=Finset.card_eq_one.mp (show (Z\(B∩H)).card=1 by omega)
  have mem:y∈Z\(B∩H):=solo ▸ Finset.mem_singleton_self y
  obtain ⟨yz,out⟩:=Finset.mem_sdiff.mp mem
  obtain ⟨yb,yl⟩:=Finset.mem_sdiff.mp yz
  have d:degree P y=1:=by
    have up:=F.outside yl
    by_contra no;apply out
    exact Finset.mem_inter.mpr ⟨yb,Finset.mem_filter.mpr ⟨bp yb,by omega⟩⟩
  have join:=Finset.sdiff_union_of_subset zhSub
  rw [solo,Finset.singleton_union] at join
  exact ⟨seven,y,yz,d,join.symm,zh⟩
end Cached8101.Cross.TriangleFrame
#print axioms Cached8101.Cross.TriangleFrame.squareSlice
namespace Cached8101.Cross.TriangleFrame
attribute [local irreducible] near
set_option maxHeartbeats 1400000
/-- The two high-degree vertices on a selected six-cycle cannot themselves form an edge. -/
theorem richNotIncident {c P L A B} (F:TriangleFrame c P L) (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (pa:P⊆A) (lb:L⊆B)
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) {p l} (pm:p∈P) (lm:l∈L)
    (dp:2<degree B p) (dl:2<degree A l):p∉near l:=by
  classical
  obtain ⟨le,y,ym,py,sy,sz⟩:=F.squareSlice ap bp pa lb aa bb e
  have ap':A⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using ap
  obtain ⟨re,q,qm,lq,sq,su⟩:=F.flip.squareSlice bp ap' lb pa bb aa ((symmetric B A).trans e)
  let U:=A∩outP L c;let Z:=B∩exterior P c
  have qout:q∉P:=(Finset.mem_sdiff.mp qm).2;have yout:y∉L:=(Finset.mem_sdiff.mp ym).2
  have six:edges P L=6:=by unfold edges;rw [Finset.sum_congr rfl F.twoL,Finset.sum_const,smul_eq_mul,F.sizeL]
  have sp:=splitShore pa B;have sp':=splitShore pa L
  have s:=Finset.sum_sdiff (f:=degree (A\P)) lb
  change edges (A\P) (B\L)+edges (A\P) L=edges (A\P) B at s
  have bgt:edges (A\P) (B\L)≤7:=by rw [symmetric L A] at re;omega
  have qy:=F.exteriorContact (mem_sameColor.mp (ap (Finset.mem_sdiff.mp qm).1)) (mem_sameColor.mp (bp (Finset.mem_sdiff.mp ym).1))
    qout yout lq py (U:=U) (Z:=Z) Finset.inter_subset_right Finset.inter_subset_right su sz (by change A\P=insert q U at sq;change B\L=insert y Z at sy;rw [←sq,←sy];exact bgt)
  have richEdge {P L B:Finset V} {p y:V} {c:Bool} (T:TriangleFrame c P L) (lb:L⊆B) (pm:p∈P)
      (eq:B\L=insert y (B∩exterior P c)) (dp:2<degree B p):p∈near y:=by
    by_contra no
    have sub:B.filter (fun i=>i∈near p)⊆L.filter (fun i=>i∈near p):=by
      intro v vm
      obtain ⟨vb,edge⟩:=Finset.mem_filter.mp vm
      refine Finset.mem_filter.mpr ⟨?_,edge⟩
      by_contra out
      have rem:v∈B\L:=Finset.mem_sdiff.mpr ⟨vb,out⟩
      rw [eq] at rem
      rcases Finset.mem_insert.mp rem with rfl|other
      · exact no (near_mem.mpr (near_mem.mp edge).symm)
      · have zero:degree P v=0:=(Finset.mem_filter.mp (Finset.mem_inter.mp other).2).2
        have on:p∈P.filter (fun x=>x∈near v):=Finset.mem_filter.mpr ⟨pm,near_mem.mpr (near_mem.mp edge).symm⟩
        have pos:=Finset.card_pos.mpr ⟨p,on⟩;change 0<degree P v at pos;omega
    have le:=Finset.card_le_card sub;change degree B p≤degree L p at le;have two:=T.twoP p pm;omega
  have yp:=richEdge F lb pm sy dp
  have lq':=richEdge F.flip pa lm sq dl
  intro pl
  have ne:p≠q:=fun z=>qout (z ▸ pm)
  have dy:l≠y:=fun z=>yout (z ▸ lm)
  have many:=Finset.one_lt_card.mpr ⟨p,Finset.mem_inter.mpr ⟨pl,yp⟩,q,Finset.mem_inter.mpr ⟨near_mem.mpr (near_mem.mp lq').symm,qy⟩,ne⟩
  exact (Nat.not_lt_of_ge (commonSmall l y dy)) many
end Cached8101.Cross.TriangleFrame
namespace Cached8101.Cross.Packing
theorem richMates {T M J} (D:Packing T M J) {c A B s} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (ta:T⊆A) (mb:M⊆B)
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) (three:(D.group s).card=3) {p l}
    (pm:p∈D.group s) (lm:l∈(D.group s).image D.mate) (dp:2<degree B p) (dl:2<degree A l):D.mate p=l:=by
  have F:=D.tripleFrame (ta.trans ap) (mb.trans bp) three
  have no:=F.richNotIncident ap bp ((Finset.filter_subset _ _).trans ta)
    (Finset.image_subset_iff.mpr fun z zm=>mb (D.mates z (Finset.mem_filter.mp zm).1)) aa bb e pm lm dp dl
  obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp lm
  by_contra diff
  have ne:p≠q:=fun eq=>diff (congrArg D.mate eq)
  exact no (D.cross q (Finset.mem_filter.mp qm).1 p (Finset.mem_filter.mp pm).1 ((Finset.mem_filter.mp qm).2.trans (Finset.mem_filter.mp pm).2.symm) ne)
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.richMates

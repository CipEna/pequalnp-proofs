import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16OccupiedDegrees
namespace Cached8101.Cross.BlockBudget.SqBare17
open SixCore (core taggedInCore)
open Bare16 (BRow pureBack)
attribute [local irreducible] core near vertices pureSigns tagged
set_option maxHeartbeats 1600000
variable {K:Candidate} {f:V→OperandId 20} {c:Bool} {R:ProfileRoute K f c}

/-- Physical targets of one group of backup clients. -/
noncomputable def targets (F:FreeRoute K f c R) (s):=(F.group s).image R.toPacking.mate
theorem targetsSub (F:FreeRoute K f c R) (s):targets F s⊆tagged f (!c):=
  Finset.image_subset_iff.mpr fun p pm=>R.toPacking.mates p (Finset.mem_filter.mp pm).1
theorem targetDisjoint (F:FreeRoute K f c R) {s t:OperandId 20} (ne:s≠t):
    Disjoint (targets F s) (targets F t):=by
  classical
  apply Finset.disjoint_left.mpr
  intro q qm qn
  obtain ⟨p,pm,h⟩:=Finset.mem_image.mp qm
  obtain ⟨r,rm,g⟩:=Finset.mem_image.mp qn
  obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pm
  obtain ⟨rt,er⟩:=Finset.mem_filter.mp rm
  have pr:p=r:=R.toPacking.unique pt rt (h.trans g.symm)
  exact ne ((pr ▸ eq).symm.trans er)

theorem groupEdges (F:FreeRoute K f c R) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) (s):
    ce (F.t s) (FreeRoute.g K f c s)≤edges (FreeRoute.G K f c s) (targets F s):=by
  classical
  let X:=FreeRoute.G K f c s;let I:=F.group s
  have cost:=(FreeRoute.erasedSum I X)
  have below:(∑p∈I,(X.erase p).card)≤∑p∈I,degree X (R.toPacking.mate p):=by
    apply Finset.sum_le_sum;intro p pm;apply Finset.card_le_card
    intro q qm;obtain ⟨ne,m⟩:=Finset.mem_erase.mp qm
    exact Finset.mem_filter.mpr ⟨m,F.forces ho pref pm (Finset.mem_union_left _ m) ne⟩
  have inj:Set.InjOn R.toPacking.mate ↑I:=fun p pm q qm=>R.toPacking.unique (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1
  change I.card*X.card-min I.card X.card≤∑q∈I.image R.toPacking.mate,degree X q
  rw [Finset.sum_image inj];omega

theorem twoCols {A U W B:Finset V} (u:U⊆B) (w:W⊆B) (dis:Disjoint U W):
    edges A U+edges A W≤edges A B:=by
  change (∑q∈U,degree A q)+(∑q∈W,degree A q)≤∑q∈B,degree A q
  rw [←Finset.sum_union dis]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset u w)

noncomputable abbrev clean (K:Candidate) (f:V→OperandId 20) (c:Bool):=clearOf (tagged f c) (fringe K f (!c))
theorem cleanCap (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {i j} (ne:i≠j) (pair:pureSigns K f c={i,j}):
    (clean K f c).card≤FreeRoute.g K f c i+FreeRoute.g K f c j:=by
  have sub:clean K f c⊆(pureSigns K f c).biUnion (FreeRoute.G K f c):=by
    intro v vm;obtain ⟨t,m⟩:=Finset.mem_sdiff.mp vm
    obtain ⟨s,sp,_,hit⟩:=corePureSign K ho (taggedInCore ho pref c t)
    exact Finset.mem_biUnion.mpr ⟨s,sp,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨t,(Finset.mem_inter.mp hit).1⟩,m⟩⟩
  have lim:=(Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [pair,Finset.sum_pair ne] at lim;exact lim

theorem cleanEdges (F:FreeRoute K f c R) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {i j} (ne:i≠j):
    ce (F.t i) (FreeRoute.g K f c i)+ce (F.t j) (FreeRoute.g K f c j)≤edges (clean K f c) (tagged f (!c)):=by
  have sub (s):FreeRoute.G K f c s⊆clean K f c:=FreeRoute.clearSub Finset.inter_subset_left
  have fit (s):ce (F.t s) (FreeRoute.g K f c s)≤edges (clean K f c) (targets F s):=
    (groupEdges F ho pref s).trans (edgesMono (sub s) (Finset.Subset.refl _))
  exact (Nat.add_le_add (fit i) (fit j)).trans (twoCols (targetsSub F i) (targetsSub F j) (targetDisjoint F ne))

def dirtyCharge (r:BRow) (clearCap:Nat):Nat:=
  ce r.t r.g - (if 0<r.b then 0 else clearCap*r.g)

theorem dirtyEdges (F:FreeRoute K f c R) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (s) {cap:Nat} (capOK:(clean K f (!c)).card≤cap):
    dirtyCharge (pureBack F s) cap ≤edges (tagged f c) (targets F s \ clean K f (!c)):=by
  classical
  let J:=targets F s;let C:=clean K f (!c);let H:=FreeRoute.G K f c s
  have sub:H⊆tagged f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have bound:=groupEdges F ho pref s
  have pay:=edgesMono sub (Finset.Subset.refl (J\C))
  change edges H (J\C)≤edges (tagged f c) (J\C) at pay
  change dirtyCharge (pureBack F s) cap≤edges (tagged f c) (J\C)
  by_cases hit:0<FreeRoute.b K f c s
  · have dis:Disjoint J C:=by
      apply Finset.disjoint_left.mpr;intro v vm cm
      obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp vm
      have positive:=hit.trans_le (F.fringeNeighbors ho pref pm)
      obtain ⟨q,qm⟩:=Finset.card_pos.mp positive
      obtain ⟨qf,ed⟩:=Finset.mem_filter.mp qm
      have outside: R.toPacking.mate p∉(fringe K f c).biUnion near:=by
        simpa only [Bool.not_not] using (Finset.mem_sdiff.mp cm).2
      exact outside (Finset.mem_biUnion.mpr ⟨q,qf,near_mem.mpr (near_mem.mp ed).symm⟩)
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr dis] at pay ⊢
    simpa only [dirtyCharge,pureBack,if_pos hit,Nat.sub_zero] using bound.trans pay
  · have spl:edges H (J\C)+edges H (J∩C)=edges H J:=by
      change (∑q∈J\C,degree H q)+(∑q∈J∩C,degree H q)=∑q∈J,degree H q
      have eq:=Finset.sum_sdiff (f:=degree H) (Finset.inter_subset_left (s₁:=J) (s₂:=C))
      simpa only [Finset.sdiff_inter_self_left] using eq
    have small:edges H (J∩C)≤cap*H.card:=by
      calc
        _ ≤ ∑_q∈J∩C,H.card:=Finset.sum_le_sum (fun q _=>Finset.card_le_card (Finset.filter_subset _ H))
        _ = (J∩C).card*H.card:=by rw [Finset.sum_const,smul_eq_mul]
        _ ≤ _:=Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans capOK)
    change ce (F.t s) (FreeRoute.g K f c s)≤edges H J at bound
    change ce (F.t s) (FreeRoute.g K f c s)-(if 0<FreeRoute.b K f c s then 0 else cap*H.card)≤edges (tagged f c) (J\C)
    rw [if_neg hit];exact Nat.sub_le_of_le_add (bound.trans (spl.ge.trans (Nat.add_le_add pay small)))

def jointCharge (r s u v:BRow):Nat:=
  ce r.t r.g+ce s.t s.g+(dirtyCharge u (r.g+s.g)+dirtyCharge v (r.g+s.g))
theorem disjointCharge (F:FreeRoute K f c R) {L:ProfileRoute K f (!c)} (G:FreeRoute K f (!c) L)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {i j u v} (ij:i≠j) (pair:pureSigns K f c={i,j}) (uv:u≠v):
    jointCharge (pureBack F i) (pureBack F j) (pureBack G u) (pureBack G v)≤(actual K f c).z:=by
  let C:=clean K f c;let T:=tagged f c;let U:=tagged f (!c)
  have left:=cleanEdges F ho pref ij
  have cap:=cleanCap ho pref ij pair
  have cost (s):dirtyCharge (pureBack G s) (FreeRoute.g K f c i+FreeRoute.g K f c j)≤edges U (targets G s\C):=by
    have h:=dirtyEdges G ho pref s (cap:=FreeRoute.g K f c i+FreeRoute.g K f c j) (by simpa only [Bool.not_not] using cap)
    simpa only [Bool.not_not] using h
  have sub (s):targets G s\C⊆T\C:=Finset.sdiff_subset_sdiff_left _ (by simpa only [Bool.not_not] using targetsSub G s)
  have dis:Disjoint (targets G u\C) (targets G v\C):=(targetDisjoint G uv).mono Finset.sdiff_subset Finset.sdiff_subset
  have right:=((Nat.add_le_add (cost u) (cost v)).trans (twoCols (sub u) (sub v) dis))
  have spl:=splitShore (show C⊆T from Finset.sdiff_subset) U
  rw [symmetric (T\C) U] at spl
  change _≤edges C U at left
  change _≤edges T U
  exact (Nat.add_le_add left right).trans (by omega)
end Cached8101.Cross.BlockBudget.SqBare17
#print axioms Cached8101.Cross.BlockBudget.SqBare17.disjointCharge

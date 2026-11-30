import PEqualNP.Research.L_meta_8101.L_meta_8101_P13TwoArms
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13WedgeFrame
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1900000
theorem noDualArms {A B T M:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (ta:T⊆A) (mb:M⊆B) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15)
    (F:FringeView T M (A\T) (B\M)) (G:FringeView M T (B\M) (A\T)) (f:F.TwoArms) (g:G.TwoArms)
    (kt:T.card=6) (km:M.card=6) (z:edges T M=4) (x:edges (A\T) M=4) (w:edges (A\T) (B\M)=3)
    (cap:∀u∈A,degree B u≤3):False:=by
  classical
  let U:=A\T;let Y:=B\M
  have uj:=Finset.card_sdiff_add_card_eq_card ta
  have yj:=Finset.card_sdiff_add_card_eq_card mb
  have su:=missedCost U Y;have sy:=missedCost Y U
  change edges U Y=3 at w
  rw [symmetric Y U,w] at sy;rw [w] at su
  change U.card+T.card=A.card at uj
  change Y.card+M.card=B.card at yj
  have cu:(clearOf U Y).Nonempty:=Finset.card_pos.mp (by omega)
  have cy:(clearOf Y U).Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨u,uc⟩:=cu
  have uf:u∈U:=(Finset.mem_sdiff.mp uc).1
  obtain ⟨ua,ut⟩:=Finset.mem_sdiff.mp uf
  have loc (l) (lb:l∈B) (h:u∈near l):l∈M ∧ l∉G.D.C:=by
    have lm:l∈M:=by
      by_contra no
      exact (Finset.mem_sdiff.mp uc).2 (Finset.mem_biUnion.mpr ⟨l,Finset.mem_sdiff.mpr ⟨lb,no⟩,h⟩)
    exact ⟨lm,fun mem=>(Finset.mem_sdiff.mp (G.clear.le mem)).2 (Finset.mem_biUnion.mpr ⟨u,uf,reflectEdge h⟩)⟩
  have hd:F.targets.card=2:=F.targetCard.trans f.1
  have cs:F.D.C.card=2:=(congrArg Finset.card (F.allLow f)).trans f.1
  have ds:G.D.C.card=2:=(congrArg Finset.card (G.allLow g)).trans g.1
  have cc:(clearOf M U).card=2:=(congrArg Finset.card G.clear).symm.trans ds
  have sat:edges U M+(clearOf M U).card=M.card:=by change edges U M=4 at x;omega
  have upper:degree B u≤2:=by
    by_contra! rich
    have upper:=cap u ua
    have sub:(B.filter fun l=>l∈near u)⊆F.targets:=by
      intro l nearL
      obtain ⟨lb,h⟩:=Finset.mem_filter.mp nearL
      have ul:=reflectEdge h
      obtain ⟨lm,dirty⟩:=loc l lb ul
      have two:=threeNeighbor ap bp aa bb e ua (by omega) lb ul
      have one:=oneDirtyDegree sat lm (fun mc=>dirty (G.clear.ge mc))
      have sum:=splitShore ta ({l}:Finset V)
      change edges U {l}+edges T {l}=edges A {l} at sum
      simp only [edges,Finset.sum_singleton] at sum
      obtain ⟨p,pm⟩:=Finset.card_pos.mp (show 0<degree T l by omega)
      obtain ⟨pt,hp⟩:=Finset.mem_filter.mp pm
      exact F.dirtyEdge G f g ⟨u,uc⟩ z pt lm dirty hp
    have lim:=Finset.card_le_card sub
    change degree B u≤F.targets.card at lim
    omega
  obtain ⟨p,q,pq,pair⟩:=Finset.card_eq_two.mp cs
  have pc:p∈F.D.C:=pair.ge (by simp)
  have qc:q∈F.D.C:=pair.ge (by simp)
  have pt:=F.D.clean pc;have qt:=F.D.clean qc
  have up:u≠p:=fun eq=>ut (eq ▸ pt)
  have uq:u≠q:=fun eq=>ut (eq ▸ qt)
  let l:=F.D.mate q;let m:=F.D.mate p
  have lm:l≠m:=fun eq=>pq (F.D.inj qt pt eq).symm
  have sides (v) (vc:v∈F.D.C):F.D.mate v∈F.targets:=Finset.mem_image.mpr ⟨v,(F.allLow f).le vc,rfl⟩
  have lb:=mb (F.targetSub (sides q qc));have mb':=mb (F.targetSub (sides p pc))
  have ul:u∈near l:=F.targetEdge uc (sides q qc)
  have um:u∈near m:=F.targetEdge uc (sides p pc)
  have all (a b) (ac:a∈F.D.C) (bc:b∈F.D.C) (ab:a≠b) (abpair:F.D.C={a,b}):
      (B.filter fun y=>y∈near a)={F.D.mate b}:=by
    have h1:=(Finset.mem_filter.mp ((F.allLow f).le ac)).2
    have h2:=(Finset.mem_filter.mp ((F.allLow f).le bc)).2
    have edge:=F.D.force a ac b (F.D.clean bc) (h1.trans h2.symm) ab
    ext y
    constructor
    · intro hit
      obtain ⟨yb,adj⟩:=Finset.mem_filter.mp hit
      have ay:=reflectEdge adj
      have ym:y∈M:=by
        by_contra hh
        exact (Finset.mem_sdiff.mp (F.clear.le ac)).2 (Finset.mem_biUnion.mpr ⟨y,Finset.mem_sdiff.mpr ⟨yb,hh⟩,ay⟩)
      obtain ⟨v,vc,ne,eq⟩:=F.cleanEdge G f g ⟨u,uc⟩ cy z ac ym ay
      rw [abpair,Finset.mem_insert,Finset.mem_singleton] at vc
      exact Finset.mem_singleton.mpr (eq.symm.trans (congrArg F.D.mate (vc.resolve_left ne)))
    · intro mem;obtain rfl:=Finset.mem_singleton.mp mem
      exact Finset.mem_filter.mpr ⟨mb (F.targetSub (sides b bc)),reflectEdge edge⟩
  have rowP:=all p q pc qc pq pair
  have rowQ:=all q p qc pc pq.symm (pair.trans (Finset.pair_comm _ _))
  have dp:degree B p=1:=(congrArg Finset.card rowP).trans (Finset.card_singleton _)
  have dq:degree B q=1:=(congrArg Finset.card rowQ).trans (Finset.card_singleton _)
  have pl:p∈near l:=reflectEdge (Finset.mem_filter.mp (rowP.ge (Finset.mem_singleton_self _))).2
  have qm:q∈near m:=reflectEdge (Finset.mem_filter.mp (rowQ.ge (Finset.mem_singleton_self _))).2
  have pn:p∉near m:=fun hp=>lm (Finset.mem_singleton.mp (rowP.le (Finset.mem_filter.mpr ⟨mb',reflectEdge hp⟩))).symm
  have qn:q∉near l:=fun hp=>lm (Finset.mem_singleton.mp (rowQ.le (Finset.mem_filter.mpr ⟨lb,reflectEdge hp⟩)))
  obtain ⟨L,fr,ll,mm⟩:=wedgeFrame up uq pq lm (mem_sameColor.mp (ap ua)) (mem_sameColor.mp (ap (ta pt))) (mem_sameColor.mp (ap (ta qt)))
    (mem_sameColor.mp (bp lb)) (mem_sameColor.mp (bp mb')) ul um pl qm pn qn
  have subset:({l,m}:Finset V)⊆B∩L:=by
    intro v vm;rcases Finset.mem_insert.mp vm with rfl|m'
    · exact Finset.mem_inter.mpr ⟨lb,ll⟩
    · obtain rfl:=Finset.mem_singleton.mp m';exact Finset.mem_inter.mpr ⟨mb',mm⟩
  have two:=Finset.card_le_card subset
  rw [Finset.card_pair lm] at two
  have both:({l,m}:Finset V)⊆B.filter fun y=>y∈near u:=by
    intro v vm;rcases Finset.mem_insert.mp vm with rfl|m'
    · exact Finset.mem_filter.mpr ⟨lb,reflectEdge ul⟩
    · obtain rfl:=Finset.mem_singleton.mp m';exact Finset.mem_filter.mpr ⟨mb',reflectEdge um⟩
  have lo:=Finset.card_le_card both
  rw [Finset.card_pair lm] at lo
  change 2≤degree B u at lo
  have ep:edges {u,p,q} B=4:=by
    rw [symmetric];simp [edges,up,uq,pq,dp,dq,show degree B u=2 by omega]
  have failure:=fr.openWedge ap bp (by
    intro v vm;simp only [Finset.mem_insert,Finset.mem_singleton] at vm
    rcases vm with rfl|rfl|rfl;exact ua;exact ta pt;exact ta qt) aa bb two ep
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.noDualArms


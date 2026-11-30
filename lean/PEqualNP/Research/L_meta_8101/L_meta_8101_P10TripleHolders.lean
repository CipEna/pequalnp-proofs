import PEqualNP.Research.L_meta_8101.L_meta_8101_P10TwoCrowns
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 750000
namespace Packing
variable {T M : Finset V} {U : Finset (OperandId 20)} (D : Packing T M U)
theorem allTriples (k : T.card=9) (three : U.card≤3) :
    U.card=3 ∧ ∀s∈U,(D.group s).card=3 := by
  classical
  have h:=Finset.sum_le_sum (s:=U) (fun j _ => D.groupCapThree j)
  rw [D.groupSum,Finset.sum_const,smul_eq_mul,k] at h
  refine ⟨by omega,?_⟩
  intro s su
  by_contra! diff
  have cap:=D.groupCapThree s
  have small:=Finset.sum_lt_sum (s:=U) (fun j _ => D.groupCapThree j) ⟨s,su,by omega⟩
  rw [D.groupSum,Finset.sum_const,smul_eq_mul,k] at small; omega

/-- In a three-member off-diagonal block, the third vertex already consumes the unique common neighbor of two partner lines. -/
theorem tripleMiss {s b} (three : 3≤(D.group s).card) (bt : b∈T) (outside : D.label b≠s) :
    ∃p∈D.group s,b∉near (D.mate p) := by
  classical
  by_contra! all
  obtain ⟨r,rg⟩:=Finset.card_pos.mp (show 0<(D.group s).card by omega)
  have er:=Finset.card_erase_add_one rg
  obtain ⟨p,pg,q,qg,pq⟩:=Finset.one_lt_card.mp (show 1<((D.group s).erase r).card by omega)
  obtain ⟨pr,ps⟩:=Finset.mem_erase.mp pg; obtain ⟨qr,qs⟩:=Finset.mem_erase.mp qg
  have rt:=(Finset.mem_filter.mp rg).1
  have toR (i) (ig : i∈D.group s) (ir : i≠r) : r∈near (D.mate i):=by
    obtain ⟨it,il⟩:=Finset.mem_filter.mp ig
    exact D.cross i it r rt (il.trans (Finset.mem_filter.mp rg).2.symm) ir.symm
  have diff : D.mate p≠D.mate q:=fun eq => pq (D.unique (Finset.mem_filter.mp ps).1 (Finset.mem_filter.mp qs).1 eq)
  have small:=commonSmall _ _ diff
  have eq:=Finset.card_le_one.mp small b (Finset.mem_inter.mpr ⟨all p ps,all q qs⟩)
    r (Finset.mem_inter.mpr ⟨toR p ps pr,toR q qs qr⟩)
  exact outside (eq ▸ (Finset.mem_filter.mp rg).2)
end Packing
variable {K : Candidate} {f : V→OperandId 20} {c U} {D : Packing (tagged f c) (tagged f (!c)) U}
theorem LabelRoute.tripleHolds (r : LabelRoute K f c D) {s b} (three : 3≤(D.group s).card)
    (bt : b∈tagged f c) (bs : b∈vertices K.A K.B s) : D.label b=s := by
  by_contra diff; obtain ⟨p,pg,miss⟩:=D.tripleMiss three bt diff
  obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  exact miss (r.contains p pt b bt (ps ▸ bs) (fun eq => diff (eq ▸ ps)))

theorem LabelRoute.spreadTriples (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {j} (one : pureSigns K f c={j}) (ex : mixed K f c=U)
    (k : (tagged f c).card=9) (three : ∀s∈U,(D.group s).card=3) : False := by
  classical
  let T:=tagged f c
  obtain ⟨p0,p0t⟩:=Finset.card_pos.mp (show 0<T.card from k ▸ (by decide : 0<9))
  let s:=D.label p0
  have su : s∈U:=D.labels _ p0t
  have sx : s∈mixed K f c:=ex.ge su
  have notPure:=(Finset.mem_sdiff.mp sx).2
  have same : ¬vertices K.A K.B s⊆sameColor c:=by
    intro sub; apply notPure; unfold pureSigns
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (r.pool su)).1,⟨p0,r.member _ p0t⟩,sub⟩
  obtain ⟨q,qs,qc⟩:=Finset.not_subset.mp same
  have forced (b) (bm : b∈T \ D.group s) : PencilForces K b s:=by
    obtain ⟨bt,bg⟩:=Finset.mem_sdiff.mp bm
    have diff : D.label b≠s:=fun e => bg (Finset.mem_filter.mpr ⟨bt,e⟩)
    obtain ⟨p,pg,miss⟩:=D.tripleMiss (three s su).ge bt diff
    obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have bc:=mem_sameColor.mp (Finset.mem_filter.mp bt).1
    have mc:=mem_sameColor.mp (Finset.mem_filter.mp (D.mates p pt)).1
    refine ⟨p,mem_nearCover.mpr (.inl ⟨pc.trans bc.symm,fun e => diff (e ▸ ps)⟩),?_⟩
    intro i ip fits
    by_cases own : i=f p
    · have ms : D.mate p∈vertices K.A K.B i:=by rw [own,←r.same p pt]; exact (ho _).1
      have adj:=(mem_nearCover.mp (fits ms)).resolve_left (fun h => negFlip c (mc.symm.trans (h.1.trans bc)))
      exact (miss (near_mem.mpr adj.symm)).elim
    · by_cases pure : i∈pureSigns K f c
      · obtain ⟨u,up,_,bh⟩:=corePureSign K ho (taggedInCore ho pref c bt)
        have eq:=(Finset.mem_singleton.mp (one ▸ up)).trans (Finset.mem_singleton.mp (one ▸ pure)).symm
        have absent := mem_nearCover.mp (fits (eq ▸ (Finset.mem_inter.mp bh).1))
        exact (absent.elim (fun h => h.2 rfl) (plane.loopless.irrefl _)).elim
      · have iu : i∈U:=ex ▸ Finset.mem_sdiff.mpr ⟨r.only p pt i ip own,pure⟩
        exact (r.tripleHolds (three i iu).ge pt (mem_positions.mp ip)).symm.trans ps
  have z:=forcedMarkers K qs (fun e => qc (mem_sameColor.mpr e))
    (Finset.filter_subset _ _ : T⊆sameColor c) (T \ D.group s) Finset.sdiff_subset forced
  change (T \ D.group s).card≤degree T q at z
  have h:=maxDegree T q
  have part:=Finset.card_sdiff_add_card_eq_card (show D.group s⊆T from Finset.filter_subset _ _)
  change T.card=9 at k; rw [three s su,k] at part; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.LabelRoute.spreadTriples

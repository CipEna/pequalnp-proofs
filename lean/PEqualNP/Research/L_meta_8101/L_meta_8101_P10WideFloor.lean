import PEqualNP.Research.L_meta_8101.L_meta_8101_P10WideRows
namespace Cached8101.Cross.MarkerRows
attribute [local irreducible] near vertices
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
set_option maxHeartbeats 850000
structure TwoWide (K : Candidate) (f : V→OperandId 20) (c : Bool) (s t : OperandId 20) : Prop where
  distinct : s≠t
  total : ∀j∈wideSpares K f c,j=s ∨ j=t
  unionEq : tagHeld K f c s∪tagHeld K f c t=tagged f c
  leftTwo : 2≤(tagHeld K f c s \ tagHeld K f c t).card
  rightTwo : 2≤(tagHeld K f c t \ tagHeld K f c s).card

theorem twoWideCover (R : MarkerRows K f c) (large : Enough R) (someTag : (tagged f c).Nonempty)
    (few : (wideSpares K f c).card≤2) : ∃s t,TwoWide K f c s t := by
  classical
  let W:=wideSpares K f c
  have hit (p) (pt : p∈tagged f c) : ∃s∈W,p∈tagHeld K f c s:=by
    obtain ⟨s,sc,sw⟩:=R.picksWide large pt; exact ⟨s,sw,(R.dest p pt s sc).2⟩
  obtain ⟨p,pt⟩:=someTag; obtain ⟨s,sw,_⟩:=hit p pt
  have os : 2≤(tagOmit K f c s).card:=(Finset.mem_filter.mp sw).2
  obtain ⟨b,om⟩:=Finset.card_pos.mp (show 0<(tagOmit K f c s).card by omega)
  obtain ⟨t,tw,bt⟩:=hit b (Finset.mem_inter.mp om).1
  have ne : s≠t:=fun e => hitNotOmit bt (e ▸ om)
  have eq : {s,t}=W:=Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨sw,Finset.singleton_subset_iff.mpr tw⟩)
    (by simp only [Finset.card_pair ne]; exact few)
  have total (j) (jw : j∈W) : j=s ∨ j=t:=by simpa only [←eq,Finset.mem_insert,Finset.mem_singleton] using jw
  have un : tagHeld K f c s∪tagHeld K f c t=tagged f c:=by
    apply Finset.Subset.antisymm (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    intro q qt; obtain ⟨j,jw,qj⟩:=hit q qt
    rcases total j jw with rfl|rfl
    · exact Finset.mem_union_left _ qj
    · exact Finset.mem_union_right _ qj
  have exc {i j} (wi : i∈W) (all : tagHeld K f c i∪tagHeld K f c j=tagged f c) :
      2≤(tagHeld K f c j \ tagHeld K f c i).card:=by
    have sub : tagOmit K f c i⊆tagHeld K f c j \ tagHeld K f c i:=by
      intro q qo; have miss : q∉tagHeld K f c i:=fun h => hitNotOmit h qo
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (all.ge (Finset.mem_inter.mp qo).1)).resolve_left miss,miss⟩
    exact (Finset.mem_filter.mp wi).2.trans (Finset.card_le_card sub)
  exact ⟨s,t,ne,total,un,exc tw (by rw [Finset.union_comm,un]),exc sw un⟩

theorem twoWideSize (R : MarkerRows K f c) (large : Enough R) {s t} (D : TwoWide K f c s t) :
    (tagged f c).card≤8 ∧ ((tagged f c).card=8 →
      (tagHeld K f c s).card=4 ∧ (tagHeld K f c t).card=4 ∧ Disjoint (tagHeld K f c s) (tagHeld K f c t)) := by
  classical
  let X:=tagHeld K f c s; let Y:=tagHeld K f c t
  let k:=(tagged f c).card
  have l:=R.sideSizes large D.total
  have r:=R.sideSizes large (fun j jw => (D.total j jw).symm)
  change (2≤(X \ Y).card → X.card≤5) ∧ (3≤(X \ Y).card → X.card≤4) at l
  change (2≤(Y \ X).card → Y.card≤5) ∧ (3≤(Y \ X).card → Y.card≤4) at r
  have x : 2≤(X \ Y).card:=D.leftTwo; have y : 2≤(Y \ X).card:=D.rightTwo
  have a:=l.1 x; have b:=r.1 y
  have un : X∪Y=tagged f c:=D.unionEq
  have eq:=Finset.card_union_add_card_inter X Y; rw [un] at eq
  have xl:=Finset.card_sdiff_add_card_inter X Y
  have yr:=Finset.card_sdiff_add_card_inter Y X; rw [Finset.inter_comm Y X] at yr
  constructor
  · by_contra! big; have h:=l.2 (by omega); have g:=r.2 (by omega); omega
  · intro eight
    have h : X.card≤4:=by
      by_contra! five
      have ex : (X \ Y).card≤2:=by by_contra! z; exact (by omega : ¬X.card≤4) (l.2 z)
      omega
    have g : Y.card≤4:=by
      by_contra! five
      have ex : (Y \ X).card≤2:=by by_contra! z; exact (by omega : ¬Y.card≤4) (r.2 z)
      omega
    refine ⟨by change X.card=4; omega,by change Y.card=4; omega,?_⟩
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by change (X∩Y).card=0; omega))

theorem threeWideNine (R : MarkerRows K f c) (nine : 9≤(tagged f c).card) : 3≤(wideSpares K f c).card := by
  by_contra! few
  obtain ⟨s,t,D⟩:=R.twoWideCover (R.enoughNine nine) (Finset.card_pos.mp (by omega)) (by omega)
  have h:=(R.twoWideSize (R.enoughNine nine) D).1; omega
end Cached8101.Cross.MarkerRows
#print axioms Cached8101.Cross.MarkerRows.threeWideNine

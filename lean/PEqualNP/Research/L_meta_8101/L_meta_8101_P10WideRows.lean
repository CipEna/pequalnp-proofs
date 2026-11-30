import PEqualNP.Research.L_meta_8101.L_meta_8101_P10MarkerRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ThreePencils
namespace Cached8101.Cross
attribute [local irreducible] near vertices
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
set_option maxHeartbeats 700000
namespace MarkerRows
abbrev Enough (R : MarkerRows K f c) := ∀p∈tagged f c,degree (tagged f c) (R.mate p)+3<(tagged f c).card
theorem enoughNine (R : MarkerRows K f c) (nine : 9≤(tagged f c).card) : Enough R := by
  intro p _; have h:=maxDegree (tagged f c) (R.mate p); omega
theorem picksWide (R : MarkerRows K f c) (large : Enough R) {p} (pt : p∈tagged f c) :
    ∃s∈R.choices p,s∈wideSpares K f c := by
  classical
  by_contra! none
  have sum:=Finset.sum_le_sum (s:=R.choices p) (fun s sm => (show (tagOmit K f c s).card≤1 by
    by_contra! many; exact none s sm (Finset.mem_filter.mpr ⟨(R.dest p pt s sm).1,many⟩)))
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at sum
  let N:=(tagged f c).filter (fun q => q∈near (R.mate p))
  have sub : (tagged f c).erase p⊆N∪(R.choices p).biUnion (tagOmit K f c):=by
    intro q qm; rcases Finset.mem_union.mp (R.cover p pt qm) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp qm).2,h⟩)
    · exact Finset.mem_union_right _ h
  have v:=Finset.card_le_card sub
  have w:=Finset.card_union_le N ((R.choices p).biUnion (tagOmit K f c))
  have z:=Finset.card_biUnion_le (s:=R.choices p) (t:=tagOmit K f c)
  have h:=R.width p pt; have d : N.card+3<(tagged f c).card:=large p pt
  have g:=Finset.card_erase_add_one pt; omega

theorem onlyWideMiss (R : MarkerRows K f c) (large : Enough R) {p s} (pt : p∈tagged f c)
    (only : ∀i∈wideSpares K f c,p∈tagHeld K f c i → i=s) :
    ((tagHeld K f c s) \ near (R.mate p)).card≤2 := by
  classical
  obtain ⟨w,wr,ww⟩:=R.picksWide large pt
  have ws:=only w ww (R.dest p pt w wr).2
  have sr : s∈R.choices p:=ws ▸ wr
  let J:=(R.choices p).erase s
  have one (i) (im : i∈J) : (tagOmit K f c i).card≤1:=by
    obtain ⟨diff,ir⟩:=Finset.mem_erase.mp im
    by_contra! many
    have h:=R.dest p pt i ir
    exact diff (only i (Finset.mem_filter.mpr ⟨h.1,many⟩) h.2)
  have total:=Finset.sum_le_sum one
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at total
  have sub : tagHeld K f c s \ near (R.mate p) ⊆ insert p (J.biUnion (tagOmit K f c)) := by
    intro b bh
    obtain ⟨bs,bn⟩:=Finset.mem_sdiff.mp bh
    by_cases eq : b=p
    · exact Finset.mem_insert.mpr (.inl eq)
    obtain ⟨i,ir,bi⟩:=Finset.mem_biUnion.mp ((Finset.mem_union.mp (R.cover p pt
      (Finset.mem_erase.mpr ⟨eq,(Finset.mem_inter.mp bs).1⟩))).resolve_left bn)
    have ne : i≠s:=fun e => hitNotOmit bs (e ▸ bi)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨ne,ir⟩,bi⟩))
  have sz : J.card+1=(R.choices p).card:=Finset.card_erase_add_one sr
  have w:=R.width p pt
  have bu:=Finset.card_biUnion_le (s:=J) (t:=tagOmit K f c)
  have cap:=(Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  omega

theorem sideSizes (R : MarkerRows K f c) (large : Enough R) {s t}
    (whole : ∀j∈wideSpares K f c,j=s ∨ j=t) :
    let H:=tagHeld K f c s
    let E:=H \ tagHeld K f c t
    (2≤E.card → H.card≤5) ∧ (3≤E.card → H.card≤4) := by
  classical
  let H:=tagHeld K f c s
  let E:=H \ tagHeld K f c t
  have tag (p) (pm : p∈E) : p∈tagged f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp pm).1).1
  have miss (p) (pm : p∈E) : (H \ near (R.mate p)).card≤2:=by
    apply R.onlyWideMiss large (tag p pm)
    intro j jw pj
    exact (whole j jw).resolve_right (fun e => (Finset.mem_sdiff.mp pm).2 (e ▸ pj))
  have inj {p q} (pm : p∈E) (qm : q∈E) (ne : p≠q) : R.mate p≠R.mate q:=fun eq => ne (R.unique (tag p pm) (tag q qm) eq)
  constructor
  · intro two; obtain ⟨p,pm,q,qm,ne⟩:=Finset.one_lt_card.mp two
    exact twoAlmostPencils (inj pm qm ne) (miss p pm) (miss q qm)
  · intro three; change 3≤E.card at three
    obtain ⟨p,pm⟩:=Finset.card_pos.mp (show 0<E.card by omega)
    have h:=Finset.card_erase_add_one pm
    obtain ⟨q,qm,v,vm,qv⟩:=Finset.one_lt_card.mp (show 1<(E.erase p).card by omega)
    obtain ⟨qp,qe⟩:=Finset.mem_erase.mp qm; obtain ⟨vp,ve⟩:=Finset.mem_erase.mp vm
    exact threeAlmostPencils (inj pm qe qp.symm) (inj pm ve vp.symm) (inj qe ve qv) (miss p pm) (miss q qe) (miss v ve)
end MarkerRows
end Cached8101.Cross
#print axioms Cached8101.Cross.MarkerRows.sideSizes

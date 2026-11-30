import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Charge
namespace Cached8101.Cross.Packing
attribute [local irreducible] near
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
set_option maxHeartbeats 600000
def diagonal := T.filter fun p => p∈near (D.mate p)
def triples := J.filter fun s => (D.group s).card=3
def diagonalGroup (s) := (D.group s).filter fun p => p∈near (D.mate p)
private theorem noRectangle {p q m n : V} (pq : p≠q) (mn : m≠n)
    (pm : p∈near m) (pn : p∈near n) (qm : q∈near m) (qn : q∈near n) : False := by
  have a:=Finset.one_lt_card.mpr ⟨p,Finset.mem_inter.mpr ⟨pm,pn⟩,q,Finset.mem_inter.mpr ⟨qm,qn⟩,pq⟩
  exact (Nat.not_lt_of_ge (commonSmall m n mn)) a
private theorem link {s} {p q : V} (pg : p∈D.group s) (qg : q∈D.group s) (ne : p≠q) :
    p∈near (D.mate q) := by
  obtain ⟨pt,lp⟩:=Finset.mem_filter.mp pg
  obtain ⟨qt,lq⟩:=Finset.mem_filter.mp qg
  exact D.cross q qt p pt (lq.trans lp.symm) ne
private theorem separate {s} {p q : V} (pg : p∈D.group s) (qg : q∈D.group s) (ne : p≠q) :
    D.mate p≠D.mate q := fun e => ne (D.unique (Finset.mem_filter.mp pg).1 (Finset.mem_filter.mp qg).1 e)

theorem diagonalCaps (s) : (D.diagonalGroup s).card≤1 ∧
    ((D.group s).card=3 → (D.diagonalGroup s).card=0) := by
  constructor
  · by_contra! too
    obtain ⟨p,pg,q,qg,ne⟩:=Finset.one_lt_card.mp too
    obtain ⟨pt,pm⟩:=Finset.mem_filter.mp pg
    obtain ⟨qt,qm⟩:=Finset.mem_filter.mp qg
    exact noRectangle ne (D.separate pt qt ne) pm (D.link pt qt ne) (D.link qt pt ne.symm) qm
  · intro three
    by_contra! nz
    obtain ⟨p,h⟩:=Finset.card_pos.mp (by omega : 0<(D.diagonalGroup s).card)
    obtain ⟨pg,pm⟩:=Finset.mem_filter.mp h
    have sz:=Finset.card_erase_add_one pg
    obtain ⟨q,qe,r,re,qr⟩:=Finset.one_lt_card.mp (show 1<((D.group s).erase p).card by omega)
    obtain ⟨qp,qg⟩:=Finset.mem_erase.mp qe
    obtain ⟨rp,rg⟩:=Finset.mem_erase.mp re
    exact noRectangle rp.symm (D.separate pg qg qp.symm) pm (D.link pg qg qp.symm) (D.link rg pg rp) (D.link rg qg qr.symm)

theorem diagonalSum : ∑s∈J,(D.diagonalGroup s).card=D.diagonal.card := by
  classical
  have map : (D.diagonal : Set V).MapsTo D.label ↑J := fun x xm => D.labels _ (Finset.mem_filter.mp xm).1
  have eq (s) : D.diagonalGroup s=D.diagonal.filter (fun p => D.label p=s) := by
    ext p; simp only [diagonalGroup,group,diagonal,Finset.mem_filter]; tauto
  simp only [eq]
  simpa using Finset.sum_fiberwise_of_maps_to map (fun _ => (1:Nat))

/-- Distinct triple classes have disjoint three-point supports and disjoint sets of partner lines. The three forced off-diagonal pairs in each direction give a six-cycle with no matched diagonal. -/
theorem triangleCounts : T.card≤2*J.card+D.triples.card ∧ D.diagonal.card+D.triples.card≤J.card := by
  classical
  have a (s) (_ : s∈J) : (D.group s).card≤2+(if (D.group s).card=3 then 1 else 0) := by
    have c:=D.groupCapThree s; split <;> omega
  have b (s) (_ : s∈J) : (D.diagonalGroup s).card+(if (D.group s).card=3 then 1 else 0)≤1 := by
    have c:=D.diagonalCaps s; split <;> omega
  have w:=Finset.sum_le_sum a; have v:=Finset.sum_le_sum b
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_boole,Nat.mul_one,D.groupSum,D.diagonalSum] at w v
  change T.card≤J.card*2+D.triples.card at w
  exact ⟨by omega,v⟩

/-- The forced off-diagonal incidence budget and the actual matched diagonal edges are disjoint. -/
theorem diagonalEnergy : (∑s∈J,(D.group s).card*((D.group s).card-1))+D.diagonal.card≤edges T M := by
  classical
  have map : (T : Set V).MapsTo D.label ↑J := fun x xm => D.labels x xm
  have point (s) (_ : s∈J) : (D.group s).card*((D.group s).card-1)+(D.diagonalGroup s).card ≤
      ∑p∈D.group s, degree T (D.mate p) := by
    have cut (p) (pm : p∈D.group s) : (D.group s).card-1+(if p∈near (D.mate p) then 1 else 0)≤degree T (D.mate p) := by
      split
      · rename_i diag
        have sub : D.group s⊆T.filter (fun q => q∈near (D.mate p)) := by
          intro q qm
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp qm).1,?_⟩
          by_cases eq : q=p
          · exact eq ▸ diag
          · exact D.link qm pm eq
        have pos:=Finset.card_pos.mpr ⟨p,pm⟩
        have h:=Finset.card_le_card sub
        change (D.group s).card≤degree T (D.mate p) at h
        omega
      · have up:=D.groupOut pm; omega
    have total:=Finset.sum_le_sum cut
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id,diagonalGroup] using total
  have upper:=Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,D.diagonalSum] at upper
  unfold group at upper
  rw [Finset.sum_fiberwise_of_maps_to map] at upper
  have into : (∑p∈T,degree T (D.mate p))≤edges T M := by
    unfold edges; rw [←Finset.sum_image D.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr D.mates)
  exact upper.trans into
theorem diagonalBounds : D.diagonal.card≤J.card ∧ T.card+D.diagonal.card≤3*J.card ∧
    2*T.card+D.diagonal.card≤edges T M+2*J.card ∧ 4*T.card+D.diagonal.card≤edges T M+6*J.card := by
  have a (n : Nat) (cap : n≤3) : 2*n≤n*(n-1)+2 ∧ 4*n≤n*(n-1)+6 := by interval_cases n <;> decide
  have h:=Finset.sum_le_sum (s:=J) (fun s _ => (a _ (D.groupCapThree s)).1)
  have g:=Finset.sum_le_sum (s:=J) (fun s _ => (a _ (D.groupCapThree s)).2)
  rw [←Finset.mul_sum,D.groupSum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at h g
  have en:=D.diagonalEnergy; have tr:=D.triangleCounts
  omega
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.diagonalBounds


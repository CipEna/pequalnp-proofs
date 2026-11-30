import PEqualNP.Research.L_meta_8101.L_meta_8101_P23DiscountCase
namespace Cached8101.Cross.BlockBudget.Front21
open FreeRoute (g G)
attribute [local irreducible] SixCore.core near vertices pureSigns
set_option maxHeartbeats 1800000
/-- Extra tagged degree forced by a backup group at any of its clear tagged holders. -/
def backupSpill (t g:Nat):Nat:=if g=0 then 0 else t-3
theorem tagSpillBudget {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (small:(paired f).card≤7):
    (∑s∈labelsAll K f c,R.n s*(R.n s-1))+
    (∑s∈freeFor K f c,backupSpill (F.t s) (g K f c s))≤(actual K f c).z:=by
  classical
  let T:=tagged f c
  let Q:=tagged f (!c)
  let base (p:V):=R.n (R.toPacking.label p)-1
  let slack (p:V):=degree Q p-base p
  have point p (pm:p∈T):base p≤degree Q p:=by
    have member:p∈R.toPacking.group (R.toPacking.label p):=Finset.mem_filter.mpr ⟨pm,rfl⟩
    have h:=R.toPacking.groupIn member
    change R.n (R.toPacking.label p)≤degree Q p+1 at h
    dsimp only [base];omega
  have account:(∑s∈labelsAll K f c,R.n s*(R.n s-1))=∑p∈T,base p:=by
    have map:(T:Set V).MapsTo R.toPacking.label ↑(labelsAll K f c):=R.toPacking.labels
    have eq (s): R.n s*(R.n s-1)=∑p∈R.toPacking.group s,base p:=by
      trans ∑p∈R.toPacking.group s,(R.n s-1)
      · simp only [Finset.sum_const,smul_eq_mul]
      · apply Finset.sum_congr rfl;intro p pm;exact congrArg (fun n=>R.n n-1) (Finset.mem_filter.mp pm).2.symm
    simp_rw [eq];unfold Packing.group;exact Finset.sum_fiberwise_of_maps_to map base
  have budget:(∑p∈T,base p)+(∑p∈T,slack p)=(actual K f c).z:=by
    rw [←Finset.sum_add_distrib,show (actual K f c).z=edges Q T from symmetric T Q]
    apply Finset.sum_congr rfl;intro p pm;dsimp only [slack];have h:=point p pm;omega
  rw [account,←budget]
  apply Nat.add_le_add_left
  let charge (s:OperandId 20):=backupSpill (F.t s) (g K f c s)
  change (∑s∈freeFor K f c,charge s)≤_
  by_cases existsPos:∃s∈freeFor K f c,0<charge s
  · obtain ⟨s,sm,positive⟩:=existsPos
    have facts (i) (pos:0<charge i):0<g K f c i ∧ 4≤F.t i:=by
      unfold charge backupSpill at pos;split at pos <;> omega
    have fs:=facts s positive
    have unique (j) (jm:j∈freeFor K f c) (ne:j≠s):charge j=0:=by
      by_contra! hp
      have fj:=facts j (by omega)
      have sub:({j,s}:Finset (OperandId 20))⊆freeFor K f c:=by
        intro u um;simp only [Finset.mem_insert,Finset.mem_singleton] at um
        rcases um with rfl|rfl <;> assumption
      have count:=Finset.sum_le_sum_of_subset (f:=F.t) sub
      rw [Finset.sum_pair ne,F.count ho] at count
      omega
    rw [Finset.sum_eq_single s unique (fun ns=>False.elim (ns sm))]
    obtain ⟨p,pg⟩:=Finset.card_pos.mp fs.1
    have pt:p∈T:=FreeRoute.taggedClearMem pg
    have deg:=F.clearIncoming ho pref pg
    have lim:=R.toPacking.groupCapThree (R.toPacking.label p)
    change R.n (R.toPacking.label p)≤3 at lim
    have single:charge s≤slack p:=by
      unfold charge backupSpill;rw [if_neg (by omega : ¬g K f c s=0)]
      dsimp only [slack,base,Q];omega
    exact single.trans (Finset.single_le_sum (f:=slack) (fun _ _=>Nat.zero_le _) pt)
  · push_neg at existsPos
    have zero:=Finset.sum_eq_zero (s:=freeFor K f c) (f:=charge) (fun i im=>by have h:=existsPos i im;omega)
    rw [zero];exact Nat.zero_le _
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.tagSpillBudget

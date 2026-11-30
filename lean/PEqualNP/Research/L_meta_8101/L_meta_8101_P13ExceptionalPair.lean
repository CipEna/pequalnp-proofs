import PEqualNP.Research.L_meta_8101.L_meta_8101_P13WedgeCost
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ExteriorGeometry
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1600000
theorem exceptionalProfile {c A B} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) {u:V} (um:u∈A) (d:degree B u=3):
    (∀l∈B,u∈near l → degree A l=2) ∧ ∃!l,l∈B ∧ degree A l=3 ∧ u∉near l:=by
  classical
  have sz:=Finset.card_erase_add_one um
  have rem:=Finset.sum_erase_add A (degree B) um
  change edges B (A.erase u)+degree B u=edges B A at rem
  rw [symmetric B A,symmetric B (A.erase u)] at rem
  obtain ⟨prof,one⟩:=twelvePencils (A:=A.erase u) ((Finset.erase_subset _ _).trans ap) bp (by omega) bb (by omega)
  have cap (l) (lm:l∈B):degree A l≤3:=by
    have ok:∀d:Fin 6,admissibleDegree 10 10 15 d.val=true → d.val≤3:=by decide
    exact ok ⟨_,Nat.lt_succ_of_le (maxDegree A l)⟩ (by simpa only [aa,bb,e] using selectedDegree ap bp lm)
  have changeDegree (l): degree (A.erase u) l+(if u∈near l then 1 else 0)=degree A l:=by
    have row: ((A.erase u).filter fun p=>p∈near l)=(A.filter fun p=>p∈near l).erase u:=by ext p;simp [and_assoc]
    unfold degree;rw [row]
    by_cases hit:u∈near l
    · rw [if_pos hit];exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨um,hit⟩)
    · rw [if_neg hit,Finset.erase_eq_of_notMem (fun h=>hit (Finset.mem_filter.mp h).2),Nat.add_zero]
  have neighbors (l) (lm:l∈B) (inc:u∈near l):degree A l=2:=by
    have eq:=changeDegree l
    rw [if_pos inc] at eq
    have odd:=prof l (bp lm)
    have hi:=cap l lm
    rcases odd with h|h <;> omega
  obtain ⟨l,lm⟩:=Finset.card_pos.mp (show 0<frequency (A.erase u) B 3 by omega)
  obtain ⟨lb,deg⟩:=Finset.mem_filter.mp lm
  change degree (A.erase u) l=3 at deg
  have no:u∉near l:=by intro inc;have c:=changeDegree l; rw [if_pos inc] at c;have z:=cap l lb;omega
  have eq:=changeDegree l
  rw [if_neg no,deg] at eq
  refine ⟨neighbors,l,⟨lb,by omega,no⟩,?_⟩
  intro z zh
  exact richUnique bp (by simpa only [Bool.not_not] using ap) bb aa ((symmetric B A).trans e) zh.1 lb (by rw [zh.2.1];decide) (by omega)
end Cached8101.Cross
#print axioms Cached8101.Cross.exceptionalProfile


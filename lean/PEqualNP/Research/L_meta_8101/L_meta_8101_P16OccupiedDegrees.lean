import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BackupLayers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Uncontacted
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1000000
theorem momentReserve {A B:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)):
    10*A.card+pairSum A B≤2*edges A B+A.card.choose 2+3*(21-B.card) ∧
    15*A.card+pairSum A B≤3*edges A B+A.card.choose 2+6*(21-B.card):=by
  let R:=sameColor (!c) \ B
  have rs:R.card+B.card=21:=(Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have es:edges A R+edges A B=5*A.card:=(Finset.sum_sdiff bp).trans (total ap)
  have ps:pairSum A R+pairSum A B=pairSum A (sameColor (!c)):=Finset.sum_sdiff bp
  have cap:pairSum A (sameColor (!c))≤A.card.choose 2:=pairs _ _
  obtain ⟨u,v,_⟩:=tangents A R
  omega
theorem fourQuota {A B:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (a:A.card=10) (b:B.card=9) (e:edges A B=15): (depth A B 4).card≤1:=by
  have res:=(momentReserve ap bp).1;rw [a,b,e] at res
  have chk:∀n:Fin 6,6*(if 4≤n.val then 1 else 0)≤n.val.choose 2:=by decide
  have cap:=Finset.sum_le_sum (s:=B) (fun y _=>chk ⟨degree A y,Nat.lt_succ_of_le (maxDegree A y)⟩)
  rw [←Finset.mul_sum,Finset.sum_boole] at cap
  change 6*(depth A B 4).card≤pairSum A B at cap
  change 100+pairSum A B≤111 at res
  omega
theorem clearNoFringe {K f c s x} (xm:x∈FreeRoute.G K f c s):degree (fringe K f (!c)) x=0:=by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr;intro y ym
  obtain ⟨yf,yx⟩:=Finset.mem_filter.mp ym
  exact (Finset.mem_sdiff.mp xm).2 (Finset.mem_biUnion.mpr ⟨y,yf,near_mem.mpr (near_mem.mp yx).symm⟩)
namespace Packing
open PrimaryHist
theorem sevenCleanDegree {T M J} (D:Packing T M J) (tc:T.card=7) (mc:M.card=7) (jc:J.card=3)
    (cost:edges T M≤10) {v} (vm:v∈M):degree T v≤2:=by
  classical
  let n:=fun s=>(D.group s).card
  obtain ⟨s,m,e⟩:=totals J n (fun i _=>D.groupCapThree i)
  have inc:=listed (hist J n);rw [s,jc] at inc;rw [D.groupSum,tc] at m
  have chk:∀h∈all 3,h.mass=7 → 10≤h.energy:=by decide
  have en:=chk _ inc m
  have sub:T.image D.mate⊆M:=Finset.image_subset_iff.mpr D.mates
  have full:=Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn D.unique,tc,mc])
  obtain ⟨p,pt,rfl⟩:=Finset.mem_image.mp (show v∈T.image D.mate by rwa [full])
  have eq:=D.saturated pt (cost.trans (en.trans_eq e))
  change (_ : Finset V).card≤2
  rw [eq,Finset.card_erase_of_mem (show p∈D.group (D.label p) from Finset.mem_filter.mpr ⟨pt,rfl⟩)]
  have cap:=D.groupCapThree (D.label p)
  omega
end Packing
end Cached8101.Cross
#print axioms Cached8101.Cross.fourQuota
#print axioms Cached8101.Cross.Packing.sevenCleanDegree

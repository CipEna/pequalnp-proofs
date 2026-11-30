import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15PhysicalProjections
namespace Cached8101.Cross.BlockBudget.SquareSix
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def D:Caps:=⟨6,3,3,2⟩
def pairs:List (Item×Item):=[(⟨0,3,3,2,2,1⟩,⟨0,4,0,4,1,0⟩),(⟨0,4,0,4,1,0⟩,⟨0,3,3,2,2,1⟩),
(⟨0,3,3,3,0,1⟩,⟨0,4,0,3,3,0⟩),(⟨0,4,0,3,3,0⟩,⟨0,3,3,3,0,1⟩),
(⟨0,3,3,3,0,1⟩,⟨0,5,0,3,3,0⟩),(⟨0,5,0,3,3,0⟩,⟨0,3,3,3,0,1⟩),
(⟨0,4,2,4,1,0⟩,⟨2,2,1,2,2,1⟩),(⟨2,2,1,2,2,1⟩,⟨0,4,2,4,1,0⟩)]
def shapes:List (Nat×Nat×Nat×Nat):=[(2,1,4,2),(3,3,4,0),(3,3,5,0),(4,0,3,3),(4,2,2,1),(5,0,3,3)]
def first (h:Nat):Prop:=∀i:Fin 7,∀v w:Fin 4,6≤h+i.val → 3≤v.val+w.val →
  Projected.primaryOK BankA9.bound 9 6 3 0 D h v i w 0 → Projected.backOK 6 3 D h v i w 0=true →
    (h,v.val,i.val,w.val)∈shapes
instance (h):Decidable (first h):=by unfold first;infer_instance
def items (h v:Nat):List Item:=(List.range 4).flatMap fun n=> if primary D 4 n h v then
  (Projected.backups D h v).map fun (t,g,b)=>⟨n,h,v,t,g,b⟩ else []
theorem sits {r} (rr:Valid 6 3 D r):r∈items r.h r.v:=by
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le rr.2.2.1),?_⟩
  rw [ite_eq_left rr.2.2.2.2.2.2.1]
  exact List.mem_map.mpr ⟨_,Projected.backMem rr,rfl⟩
def last (h v i w:Nat):Bool:=(items h v).all fun r=>(items i w).all fun s=>
  decide ((r,s)∈pairs) || !(decide (Fits BankA9.bound 9 6 3 0 D r s zero))
theorem h0:first 0:=by decide +kernel
theorem h1:first 1:=by decide +kernel
theorem h2:first 2:=by decide +kernel
theorem h3:first 3:=by decide +kernel
theorem h4:first 4:=by decide +kernel
theorem h5:first 5:=by decide +kernel
theorem h6:first 6:=by decide +kernel
theorem f0:last 2 1 4 2=true:=by decide +kernel
theorem f1:last 3 3 4 0=true:=by decide +kernel
theorem f2:last 3 3 5 0=true:=by decide +kernel
theorem f3:last 4 0 3 3=true:=by decide +kernel
theorem f4:last 4 2 2 1=true:=by decide +kernel
theorem f5:last 5 0 3 3=true:=by decide +kernel
theorem possible {r s} (rr:Valid 6 3 D r) (ss:Valid 6 3 D s) (fit:Fits BankA9.bound 9 6 3 0 D r s zero):
    (r,s)∈pairs:=by
  have all (h:Fin 7):first h:=by fin_cases h <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  have both:=Projected.actualProjection rr ss (zeroValid ..) fit
  have inc:=all ⟨r.h,Nat.lt_succ_of_le rr.1⟩ ⟨s.h,Nat.lt_succ_of_le ss.1⟩
    ⟨r.v,Nat.lt_succ_of_le rr.2.1⟩ ⟨s.v,Nat.lt_succ_of_le ss.2.1⟩ fit.2.2.1 fit.2.2.2.1 both.1 both.2
  change (r.h,r.v,s.h,s.v)∈shapes at inc
  have ok:last r.h r.v s.h s.v=true:=by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at inc
    rcases inc with v|v|v|v|v|v
    all_goals obtain ⟨a,b,c,d⟩:=v;rw [a,b,c,d]
    · exact f0
    · exact f1
    · exact f2
    · exact f3
    · exact f4
    · exact f5
  have q:=List.all_eq_true.mp (List.all_eq_true.mp ok r (sits rr)) s (sits ss)
  simpa only [fit,decide_true,Bool.not_true,Bool.or_false,decide_eq_true_eq] using q
end Cached8101.Cross.BlockBudget.SquareSix
#print axioms Cached8101.Cross.BlockBudget.SquareSix.possible

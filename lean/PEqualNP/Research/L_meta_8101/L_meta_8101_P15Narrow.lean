import PEqualNP.Research.L_meta_8101.L_meta_8101_P15EightBounds
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def narrowGrid (n v:Nat):List Caps:=(List.range (n+1)).flatMap fun z=>(List.range (n-z+1)).flatMap fun x=>
  (List.range (n-z-x+1)).flatMap fun y=>(List.range (min v (n-z-x-y)+1)).map fun w=>⟨z,x,y,w⟩
theorem inGrid {n v} (D:Caps) (total:D.z+D.x+D.y+D.w≤n) (wc:D.w≤v):D∈narrowGrid n v:=by
  obtain ⟨z,x,y,w⟩:=D;dsimp only at total wc
  simp only [narrowGrid,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨z,by omega,x,by omega,y,by omega,w,by omega,rfl⟩
def extreme (b:Nat):List Caps:=if b=9 then [⟨14,0,0,1⟩] else [⟨12,1,2,1⟩,⟨14,0,0,2⟩]

theorem narrowNumeric {b} (sz:b=9 ∨ b=10) (D:Caps)
    (l:Next8 1 (b-8) D) (r:Next8 (b-8) 1 D.flip) (w:D.w≤b-8) (t:D.z+D.x+D.y+D.w≤b+6):
    D∈extreme b:=by
  have checked:(narrowGrid (b+6) (b-8)).all (fun F=>decide (Next8 1 (b-8) F → Next8 (b-8) 1 F.flip → F∈extreme b))=true:=by
    rcases sz with rfl|rfl <;> decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp checked D (inGrid D t w))) l r

theorem narrowWindow (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) {b} (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (ac:(core K.A K.B c).card=9) (bc:(core K.A K.B (!c)).card=b) (sz:b=9 ∨ b=10):
    let D:=actual K f c;let e:=edges (core K.A K.B c) (core K.A K.B (!c))
    b+6≤e ∧ (e=b+6 → D∈extreme b):=by
  obtain ⟨l,r,w,t⟩:=eightCriteria K ho pref c k p q ac bc sz
  dsimp only
  have take (small:edges (core K.A K.B c) (core K.A K.B (!c))≤b+6):actual K f c∈extreme b:=
    narrowNumeric sz _ l r w (t.le.trans small)
  refine ⟨?_,fun eq=>take eq.le⟩
  by_contra! less
  have a:=take less.le
  have all:(extreme b).all (fun D=>decide (b+6=D.z+D.x+D.y+D.w))=true:=by rcases sz with rfl|rfl <;> decide
  have z:=of_decide_eq_true (List.all_eq_true.mp all _ a)
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.narrowWindow


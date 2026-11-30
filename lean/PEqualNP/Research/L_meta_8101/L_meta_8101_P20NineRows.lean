import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Pair
namespace Cached8101.Cross.BlockBudget.Owners20.Nine
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
abbrev Row:=Nat×Nat
def rows:List Row:=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),
 (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,2),(2,3),(3,3)]
theorem inRows {n h:Nat} (nc:n≤3) (hc:h≤9) (nh:n≤h) (hn:0<n → h≤6) (mul:2≤n → h≤3):
    (n,h)∈rows:=(by decide +kernel : ∀n:Fin 4,∀h:Fin 10,n.val≤h.val →
      (0<n.val → h.val≤6) → (2≤n.val → h.val≤3) → (n.val,h.val)∈rows)
        ⟨n,by omega⟩ ⟨h,by omega⟩ nh hn mul
def energy (r:Row):=r.1*(r.2-1)
def capacity (r:Row):=r.2*(9-r.2)
def conclusion (a b d m:Row):Prop:=a.2=3 ∧ b.2=3 ∧ d.2=3 ∧ m.2=2
instance (a b d m):Decidable (conclusion a b d m):=by unfold conclusion;infer_instance
def check (a:Row):Prop:=∀b∈rows,3≤a.1+b.1 → ∀d∈rows,6≤a.1+b.1+d.1 → ∀m∈rows,
 a.1+b.1+d.1+m.1=9 → energy a+energy b+energy d+energy m≤16 →
 9≤a.2+b.2+d.2 → 72≤16+capacity a+capacity b+capacity d+m.2 → conclusion a b d m
instance (a):Decidable (check a):=by unfold check;infer_instance
theorem valid:∀a∈rows,check a:=by decide +kernel
end Cached8101.Cross.BlockBudget.Owners20.Nine
#print axioms Cached8101.Cross.BlockBudget.Owners20.Nine.valid

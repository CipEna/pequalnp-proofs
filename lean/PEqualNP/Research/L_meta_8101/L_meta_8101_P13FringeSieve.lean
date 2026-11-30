import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SixSquare
namespace Cached8101.Cross.BlockBudget
structure Bin where
  n:Nat
  a:Nat
  b:Nat
  deriving DecidableEq
def Bin.cost (P:Bin):Nat:=P.a*(P.n-1)+P.b*((6-P.n)-1)
def Bin.loc (P:Bin) (z fringe:Nat):Prop:=P.n≤3 ∧ P.a≤P.n ∧ P.b≤6-P.n ∧
  6≤P.a+P.b+fringe ∧ (0<P.b → 6-P.n≤4) ∧ P.cost≤z
def Bin.pay (P Q:Bin) (extra outer:Nat):Prop:=P.n*(4-extra-1)+6≤outer+(Q.a+Q.b)
def Bin.sharedCap (P Q:Bin):Nat:=if P.b=2 ∧ Q.b=2 then 3 else P.b*Q.b
def AdmitsPair (D:Caps) (P Q:Bin):Prop:=
  P.loc D.z D.y ∧ Q.loc D.z D.x ∧ P.pay Q D.w D.x ∧ Q.pay P D.w D.y ∧
  P.cost+Q.cost≤D.z+P.sharedCap Q
instance (D P Q):Decidable (AdmitsPair D P Q):=by unfold AdmitsPair Bin.loc Bin.pay;infer_instance
def bins:List Bin:=(List.range 7).flatMap fun n=>(List.range 3).flatMap fun a=>(List.range 3).map fun b=>⟨n,a,b⟩
theorem inBins (P:Bin) (n:P.n≤6) (a:P.a≤2) (b:P.b≤2):P∈bins:=by
  cases P with
  | mk n' a' b' =>
    change n'≤6 at n
    change a'≤2 at a
    change b'≤2 at b
    exact List.mem_flatMap.mpr ⟨n',List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨a',List.mem_range.mpr (by omega),List.mem_map.mpr ⟨b',List.mem_range.mpr (by omega),rfl⟩⟩⟩
def survives (D:Caps) (P Q:Bin):Prop:=D=⟨4,4,4,3⟩ ∧ P=⟨2,2,0⟩ ∧ Q=⟨2,2,0⟩
instance (D P Q):Decidable (survives D P Q):=by unfold survives;infer_instance
theorem sieveSix (D:Caps) (P Q:Bin) (d:D∈sixLeft) (p:P∈bins) (q:Q∈bins) (ok:AdmitsPair D P Q):survives D P Q:=by
  have ck:sixLeft.all (fun d=>bins.all fun s=>bins.all fun t=>decide (AdmitsPair d s t → survives d s t))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ck D d) P p) Q q) ok
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sieveSix


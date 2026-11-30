import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ColumnModel
namespace Cached8101.Cross.BlockBudget.Owner19
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def parts (n:Nat):List (Three Nat):=(List.range (n+1)).flatMap fun a=>
    (List.range (n-a+1)).map fun b=>⟨a,b,n-a-b⟩
theorem partsMem {a b c n:Nat} (h:a+b+c=n): (⟨a,b,c⟩:Three Nat)∈parts n:=by
  apply List.mem_flatMap.mpr;refine ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩⟩
  congr 1;omega
def flags:List (Three Bool):=[⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,
    ⟨false,true,true⟩,⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
def Three.map' {α β} (X:Three α) (f:α→β):Three β:=⟨f X.a,f X.b,f X.c⟩
def site (ws xs:Three Nat) (l r:Three Bool):Three Site:=
   ⟨⟨l.a,r.a,xs.a,ws.a⟩,⟨l.b,r.b,xs.b,ws.b⟩,⟨l.c,r.c,xs.c,ws.c⟩⟩
def liveFlags (ws:Three Nat) (v b:Nat):List (Three Bool):=flags.filter fun L=>
  decide (L.sum bitN=v ∧ ticks (ws.a=0) (bitN L.a)+ticks (ws.b=0) (bitN L.b)+ticks (ws.c=0) (bitN L.c)=b)
def panels (D:Caps) (r s:Item):List (Three Site):=(parts D.w).flatMap fun ws=>
  (liveFlags ws r.v r.b).flatMap fun l=>(liveFlags ws s.v s.b).flatMap fun t=>
  ((parts D.x).map fun xs=>site ws xs l t).filter fun W=>
    decide (demands W.a r s ∧ demands W.b r s ∧ demands W.c r s)
theorem inPanels {D r s W} (reg:registered W D r s):W∈panels D r s:=by
  classical
  obtain ⟨ex,ew,vl,vr,bl,br,dem⟩:=reg
  let xs:=W.map' Site.x;let ws:=W.map' Site.w;let l:=W.map' Site.l;let t:=W.map' Site.r
  have complete (F:Three Bool):F∈flags:=by obtain ⟨a,b,c⟩:=F;cases a <;> cases b <;> cases c <;> decide
  have pay (q:Site) (s:Bool):bitN (clearBit q s)=ticks (q.w=0) (bitN (has q s)):=by
    by_cases z:q.w=0 <;> simp [clearBit,ticks,bitN,z] <;> split <;> simp_all
  have ll:l∈liveFlags ws r.v r.b:=by
    apply List.mem_filter.mpr;refine ⟨complete _,decide_eq_true ⟨vl,?_⟩⟩
    change bitN _+bitN _+bitN _=_ at bl;rw [pay,pay,pay] at bl;exact bl
  have tt:t∈liveFlags ws s.v s.b:=by
    apply List.mem_filter.mpr;refine ⟨complete _,decide_eq_true ⟨vr,?_⟩⟩
    change bitN _+bitN _+bitN _=_ at br;rw [pay,pay,pay] at br;exact br
  apply List.mem_flatMap.mpr;refine ⟨ws,partsMem ew,List.mem_flatMap.mpr ⟨l,ll,List.mem_flatMap.mpr ⟨t,tt,?_⟩⟩⟩
  apply List.mem_filter.mpr;exact ⟨List.mem_map.mpr ⟨xs,partsMem ex,rfl⟩,decide_eq_true ⟨dem 0,dem 1,dem 2⟩⟩
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.inPanels

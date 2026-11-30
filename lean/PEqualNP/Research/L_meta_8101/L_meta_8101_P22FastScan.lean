import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21
def allIndex (n:Nat) (b:Fin n→Bool):Bool:=(List.finRange n).all b
theorem allIndex_ok {n} {b:Fin n→Bool}:allIndex n b=true ↔ ∀i,b i=true:=by
  simp [allIndex,List.all_eq_true]
theorem gate_ok (P:Prop) [Decidable P] (b:Bool): (if P then b else true)=true ↔ (P → b=true):=by
  by_cases h:P <;> simp [h]
def scanRows (m:Params) (pay:Atom→Bool):Bool:=
  allIndex 5 fun j=>if 0<m.num j then
  allIndex (m.k+1) fun h=>allIndex (m.u+1) fun v=>if roleGate j m h v then
  allIndex (min 3 h.val+1) fun n=>if primary m.D m.d n h v then
  allIndex ((if j=1 then 0 else h.val)+1) fun t=>
  allIndex ((if j=1 then 0 else h.val)+1) fun g=>
  allIndex ((if j=1 then 0 else v.val)+1) fun b=>if backGate j m h v n t g b then
  if j=0 then pay ⟨j,n,h,v,t,g,b,m.k-h,m.u-v⟩ else
  allIndex (m.k-h.val+1) fun mt=>allIndex (m.u-v.val+1) fun mf=>if omitGate j m mt mf then pay ⟨j,n,h,v,t,g,b,mt,mf⟩ else true
  else true else true else true else true
theorem scanRowsSound {m pay} (ok:scanRows m pay=true):∀a,Local m a → 0<m.num a.role → pay a=true:=by
  apply scanAll
  unfold scanRows at ok;unfold Scan
  simp only [allIndex_ok,gate_ok] at ok
  intro j jp h v rg n pr t g b bg
  have k:=ok j jp h v rg n pr t g b bg
  by_cases z:j=0
  · simpa only [z,ite_true] using k
  · simpa only [z,ite_false,allIndex_ok,gate_ok] using k
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.scanRowsSound

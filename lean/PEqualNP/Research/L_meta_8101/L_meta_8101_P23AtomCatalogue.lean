import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
namespace Cached8101.Cross.BlockBudget.Front21
namespace Catalogue23
def expand {α : Type} (n:Nat) (f:Fin n→List α):List α:=(List.finRange n).flatMap f
def keep {α : Type} (p:Prop) [Decidable p] (s:List α):List α:=if p then s else []
def pick {α : Type} (p:Prop) [Decidable p] (s t:List α):List α:=if p then s else t
def atoms (m:Params):List Atom:=
  expand 5 fun j=>keep (0<m.num j) <|
  expand (m.k+1) fun h=>expand (m.u+1) fun v=>keep (roleGate j m h v) <|
  expand (min 3 h.val+1) fun n=>keep (primary m.D m.d n h v) <|
  expand ((if j=1 then 0 else h.val)+1) fun t=>
  expand ((if j=1 then 0 else h.val)+1) fun g=>
  expand ((if j=1 then 0 else v.val)+1) fun b=>keep (backGate j m h v n t g b) <|
  pick (j=0) [⟨j,n,h,v,t,g,b,m.k-h,m.u-v⟩]
    (expand (m.k-h.val+1) fun mt=>expand (m.u-v.val+1) fun mf=>keep (omitGate j m mt mf) [⟨j,n,h,v,t,g,b,mt,mf⟩])
theorem allExpand {α} {n} (f:Fin n→List α) (p:α→Bool):
    (expand n f).all p=allIndex n (fun j=>(f j).all p):=by simp [expand,allIndex,List.all_flatMap]
theorem allKeep {α} (c:Prop) [Decidable c] (s:List α) (p:α→Bool):
    (keep c s).all p=if c then s.all p else true:=by by_cases h:c <;> simp [h,keep]
theorem allPick {α} (c:Prop) [Decidable c] (s t:List α) (p:α→Bool):
    (pick c s t).all p=if c then s.all p else t.all p:=by by_cases h:c <;> simp [h,pick]
theorem allScan (m:Params) (p:Atom→Bool):(atoms m).all p=scanRows m p:=by
  simp only [atoms,scanRows,allExpand,allKeep,allPick,List.all_cons,List.all_nil,Bool.and_true]
def decode (n:Nat):Atom:=
  ⟨⟨(n/4294967296)%5,Nat.mod_lt _ (by decide)⟩,(n/268435456)%16,(n/16777216)%16,
  (n/1048576)%16,(n/65536)%16,(n/4096)%16,(n/256)%16,(n/16)%16,n%16⟩
def exactList (m:Params) (codes:List Nat):Prop:=atoms m=codes.map decode
theorem sound {m codes} (h:exactList m codes) {p:Atom→Bool} (ok:codes.all (fun n=>p (decode n))=true):
    ∀a,Local m a → 0<m.num a.role → p a=true:=by
  apply scanRowsSound
  rw [←allScan,h,List.all_map]
  exact ok
end Catalogue23
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.Catalogue23.sound
